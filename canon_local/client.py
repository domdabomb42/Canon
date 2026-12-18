"""Ollama native API client; no remote provider or model installation."""
from __future__ import annotations
import json
import time
import threading
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


class InfrastructureError(RuntimeError):
    pass


class ResponseError(RuntimeError):
    pass


class OllamaClient:
    def __init__(self, url="http://127.0.0.1:11434", model="qwen3.5:4b",
                 timeout=180, retries=2, context=2048, predict=768,
                 temperature=0, keep_alive="30m"):
        self.url, self.model = url.rstrip("/"), model
        self.timeout, self.retries = timeout, retries
        self.context, self.predict = context, predict
        self.temperature, self.keep_alive = temperature, keep_alive

    def request(self, path, payload=None):
        data = None if payload is None else json.dumps(payload).encode("utf-8")
        req = Request(self.url + path, data=data,
                      headers={"Content-Type": "application/json"})
        try:
            with urlopen(req, timeout=self.timeout) as response:
                return json.load(response)
        except (URLError, TimeoutError, OSError, HTTPError) as exc:
            raise InfrastructureError(f"Ollama API {self.url}{path}: {exc}") from exc

    def check(self):
        tags = self.request("/api/tags")
        if self.model not in {m.get("name") for m in tags.get("models", [])}:
            raise InfrastructureError(f"Required local model {self.model} is unavailable")

    def generate_json(self, prompt, schema, raw_path, predict=None, think=False, context=None):
        payload = {"model": self.model, "prompt": prompt, "stream": False, "think": think,
                   "format": schema, "keep_alive": self.keep_alive,
                   "options": {"temperature": self.temperature,
                               "num_ctx": context or self.context, "num_predict": predict or self.predict}}
        last = None
        for attempt in range(self.retries + 1):
            started = time.monotonic()
            print(f"Ollama {self.model}: inference attempt {attempt+1}/{self.retries+1} "
                  f"at {self.url} (timeout {self.timeout}s)", flush=True)
            finished = threading.Event()
            def progress():
                while not finished.wait(15):
                    print(f"Ollama {self.model}: still waiting for response "
                          f"({time.monotonic()-started:.0f}s)", flush=True)
            reporter = threading.Thread(target=progress, daemon=True)
            reporter.start()
            try:
                response = self.request("/api/generate", payload)
            except InfrastructureError as exc:
                print(f"Ollama attempt {attempt+1} failed: {exc}", flush=True)
                if attempt == self.retries:
                    raise
                time.sleep(min(2 ** attempt, 16))
                continue
            finally:
                finished.set()
                reporter.join(timeout=1)
            raw_path.parent.mkdir(parents=True, exist_ok=True)
            path = raw_path.with_name(raw_path.stem + f"-attempt{attempt+1}.json")
            path.write_text(json.dumps(response, ensure_ascii=False, indent=2), encoding="utf-8")
            try:
                parsed = json.loads(response["response"])
                return parsed, {"elapsed_seconds": round(time.monotonic()-started, 3),
                                "attempts": attempt+1, "prompt_tokens": response.get("prompt_eval_count"),
                                "generated_tokens": response.get("eval_count"),
                                "model": response.get("model"), "raw_response": str(path),
                                "total_duration_ns": response.get("total_duration"),
                                "model_digest": response.get("digest")}
            except (ValueError, KeyError, TypeError) as exc:
                last = exc
                if attempt < self.retries:
                    time.sleep(min(2 ** attempt, 16))
        raise ResponseError(f"Malformed model JSON after {self.retries+1} attempts: {last}")
