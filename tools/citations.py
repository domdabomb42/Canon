"""Explicit Code citation grammar; ambiguity is reported rather than discarded."""
from __future__ import annotations
import re

START = re.compile(r"\b(?:cann?\.|canons?|canonis|canonum|canone|canonibus)\s*",re.I)
TOKEN = re.compile(r"\s*(§§?|nn?\.|et\b|and\b|\d{1,5}[A-Za-z]?|[°º/,;]|[-–—‑])",re.I)
HYPHENS={'-','–','—','‑'}

def refs(text: str) -> list[dict]:
    found=[]
    for start in START.finditer(text):
        tokens=[]
        pos=start.end()
        while (m:=TOKEN.match(text,pos)):
            if m[1]==';': break
            tokens.append((m[1],m.start(),m.end()))
            pos=m.end()
        if not tokens or not tokens[0][0][0].isdigit():
            continue
        surface=text[start.start():tokens[-1][2]].strip()
        current=[]
        mode='canon'
        plural=False
        plural_item=False
        unresolved=None
        i=0
        while i<len(tokens):
            value=tokens[i][0]
            low=value.lower()
            if value in {'§','§§'}:
                mode='paragraph';plural=value=='§§';i+=1;continue
            if low in {'n.','nn.'}:
                mode='item';plural_item=low=='nn.';i+=1;continue
            if value in {',',';','et','and'}:
                if mode=='paragraph':
                    nxt=tokens[i+1][0] if i+1<len(tokens) else ''
                    if not (plural and nxt.isdigit() and int(nxt)<=30): mode='canon'
                elif mode=='item' and value==',':
                    nxt=tokens[i+1][0] if i+1<len(tokens) else ''
                    if not (plural_item and nxt.isdigit() and int(nxt)<=30): mode='canon'
                i+=1;continue
            if value in HYPHENS:
                i+=1;continue
            if value[0].isdigit():
                if not value.isdigit():
                    unresolved='alphanumeric_canon_or_qualifier'
                    i+=1;continue
                number=int(value)
                previous=tokens[i-1][0] if i else None
                next_token=tokens[i+1][0] if i+1<len(tokens) else None
                if mode=='canon' and previous in HYPHENS and current:
                    first=int(current[-1]['target'])
                    if number>=first and number-first<=1752:
                        current.pop()
                        current += [dict(target=str(n),paragraph=None,item=None) for n in range(first,number+1)]
                    else: unresolved=f'unresolved_canon_range_{first}_{number}'
                elif mode=='canon' and next_token in {'°','º','/'} and current:
                    current[-1]['item']=str(number)
                elif mode=='paragraph' and current:
                    if previous in HYPHENS and current[-1]['paragraph']:
                        first=int(current[-1]['paragraph'])
                        if first<=number<=first+30:
                            target=current[-1]['target'];current.pop()
                            current += [dict(target=target,paragraph=str(n),item=None) for n in range(first,number+1)]
                        else: unresolved='unresolved_paragraph_range'
                    elif current[-1]['paragraph'] and plural:
                        current.append(dict(target=current[-1]['target'],paragraph=str(number),item=None))
                    else: current[-1]['paragraph']=str(number)
                elif mode=='item' and current:
                    if current[-1]['item'] is not None and plural_item:
                        current.append(dict(target=current[-1]['target'],paragraph=current[-1]['paragraph'],item=str(number)))
                    else: current[-1]['item']=str(number)
                else:
                    current.append(dict(target=str(number),paragraph=None,item=None))
                i+=1;continue
            i+=1
        for row in current:
            found.append({**row,'surface':surface,'parse_status':unresolved or 'parsed',
                          'source_span':{'start':start.start(),'end':pos}})
        if unresolved and not current:
            found.append({'target':None,'paragraph':None,'item':None,'surface':surface,
                          'parse_status':unresolved,'source_span':{'start':start.start(),'end':pos}})
    return found
