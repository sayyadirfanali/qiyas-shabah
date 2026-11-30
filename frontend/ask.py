"""A small front end for the Qiyas prototype.

The language model only turns a question into JSON. The Lean program gives
the answer. The answer in words comes from fixed templates, not from the model.

Requirements: Python 3.9+, the Lean project built with `lake build`,
and a local model served by Ollama (https://ollama.com).

    ollama pull qwen2.5:7b-instruct
    python frontend/ask.py
"""

import json
import os
import subprocess
import sys
import urllib.request

OLLAMA_URL = os.environ.get("OLLAMA_URL", "http://localhost:11434/api/chat")
MODEL = os.environ.get("QWEN_MODEL", "qwen2.5:7b-instruct")
CHALLENGES = ["whichRoot", "howSo", "whyRuling", "whyNot", "claim"]


def load_records():
    out = subprocess.run(["lake", "exe", "qiyas", "--cases"],
                         capture_output=True, text=True, check=True)
    return json.loads(out.stdout)


def roots_of(record):
    return [record["root"]] + [b["root"] for b in record["blocked"]]


def system_prompt(records):
    lines = []
    for r in records:
        lines.append(f'- id "{r["id"]}": {r["question"]} Roots: {", ".join(roots_of(r))}.')
    contexts = "\n".join(lines)
    return f"""You translate a question about qiyas al-shabah into JSON. Do not answer it.

Return only one JSON object with exactly these keys:
  "id": one of the context ids below,
  "challenge": one of {CHALLENGES},
  "root": a root name from that context, or null.

Challenges:
  whichRoot  - which root does the branch follow?
  howSo      - why is the branch similar to that root?
  whyRuling  - why does the branch get this ruling?
  whyNot     - why not this other root? (root is required)
  claim      - the user claims that the branch follows a root (root is required)

Contexts:
{contexts}

If the question fits no context, return {{"id": "none", "challenge": "none", "root": null}}."""


def parse_question(question, prompt):
    body = json.dumps({
        "model": MODEL,
        "stream": False,
        "format": "json",
        "messages": [{"role": "system", "content": prompt},
                     {"role": "user", "content": question}],
    }).encode()
    req = urllib.request.Request(OLLAMA_URL, data=body,
                                 headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req) as resp:
        content = json.loads(resp.read())["message"]["content"]
    return json.loads(content)


def valid(query, records):
    record = next((r for r in records if r["id"] == query.get("id")), None)
    if record is None or query.get("challenge") not in CHALLENGES:
        return False
    if query["challenge"] in ("whyNot", "claim"):
        return query.get("root") in roots_of(record)
    return True


def show_citations(ans):
    lines = ["  Proved in Lean:"]
    for c in ans.get("cite", []):
        lines.append(f"    {c['name']}")
        lines.append(f"      : {c['statement']}")
    return "\n".join(lines)


def render(ans):
    facts = "; ".join(ans.get("facts", []))
    status = ans["status"]
    if status == "error":
        return f"I cannot answer this: {ans.get('message')}"
    if status == "blocked":
        if ans["reason"] == "naqd":
            why = "it has a naqḍ (a counter-example from the sources)"
        elif ans["reason"] == "rival":
            why = f"the {ans['rival']} is a stronger root"
        else:
            why = "it is not similar to the branch in this question"
        return f"The {ans['root']} is not the root, because {why}.\n" + show_citations(ans)
    parts = []
    if ans.get("root"):
        parts.append(f"The branch follows the {ans['root']}.")
    if facts:
        parts.append(f"Shared facts: {facts}.")
    if ans.get("ruling"):
        parts.append(f"Ruling (ẓannī): {ans['ruling']}.")
    return " ".join(parts) + "\n" + show_citations(ans)


def main():
    records = load_records()
    prompt = system_prompt(records)
    lean = subprocess.Popen(["lake", "exe", "qiyas"], stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, text=True, bufsize=1)
    print("Ask a question about the cases. An empty line ends the session.")
    for line in sys.stdin:
        question = line.strip()
        if not question:
            break
        query = parse_question(question, prompt)
        print(f"  Parsed as: {json.dumps(query)}")
        if not valid(query, records):
            print("I can only answer questions about the listed cases and challenges.")
            continue
        lean.stdin.write(json.dumps(query) + "\n")
        lean.stdin.flush()
        print(render(json.loads(lean.stdout.readline())))
    lean.stdin.close()
    lean.wait()


if __name__ == "__main__":
    main()
