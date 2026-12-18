# Local Qwen benchmark

The prior 30-clause benchmark covered only extraction and generic Lean interfaces. It is superseded. The clause-specific candidate pipeline requires a new benchmark.

- sample_size: 30
- sample_canons: [204, 208, 223, 228, 1732, 1311, 204, 205, 206, 206, 207, 207, 209, 209, 210, 211, 212, 212, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 221, 221]
- model: qwen3.5:4b
- average_inference_seconds: 10.999966666666667
- average_total_seconds_per_clause: 18.662466666666667
- effective_generated_tokens_per_second: 21.884914802772137
- json_validity_rate: 1.0
- initial_lean_compilation_rate: 1.0
- compilation_after_repair_rate: 1.0
- repair_attempts: 0
- source_alignment: {'exact_quote': 30, 'semantic_review_required': 30}
- average_retry_overhead: 0.03333333333333333
- remaining_clauses_by_book: {'2': 1104, '3': 153, '4': 724, '5': 112, '6': 261, '7': 721}
- projected_inference_seconds_by_book: {'2': 12144.0, '3': 1683.0, '4': 7964.0, '5': 1232.0, '6': 2871.0, '7': 7931.0}
- projected_inference_seconds_overall: 33824.9
- projected_total_seconds_by_book: {'2': 20603.4, '3': 2855.4, '4': 13511.6, '5': 2090.2, '6': 4870.9, '7': 13455.6}
- projected_total_seconds_overall: 57387.1
- smoke_passed: True
- benchmark_passed: False
- unsupported_template_count: 39
- ambiguity_count: 22
- formalization_ready: False
- legacy_extraction_benchmark_passed: True
- generation_version: 1
- status: superseded_by_clause_specific_candidate_pipeline
