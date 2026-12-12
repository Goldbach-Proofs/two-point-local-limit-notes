"""Fetch only the two external source sets pinned by sources.json. Standard Python 3.10+."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import urllib.request
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
spec = json.loads((ROOT / "sources.json").read_bytes())


def get(url):
    print("Fetching", url, flush=True)
    with urllib.request.urlopen(url, timeout=120) as response:
        return response.read()


def verified(label, data, digest):
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Unexpected SHA-256 for {label}. Existing files are left intact.")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="offline check of an already hydrated checkout")
    args = parser.parse_args()
    archive = None
    pending = {}
    for mod, item in spec["modules"].items():
        dest = ROOT / "lean" / (mod.replace(".", "/") + ".lean")
        origin, source, digest = item["origin"], item["path"], item["sha256"]
        if dest.is_file():
            verified(mod, dest.read_bytes(), digest)
            continue
        if args.check or origin not in {"visio", "community"}:
            raise SystemExit(f"Missing {dest.relative_to(ROOT)}")
        repo, commit = spec["repositories"][origin]
        if origin == "visio":
            if archive is None:
                archive = ZipFile(io.BytesIO(get(f"https://codeload.github.com/{repo}/zip/{commit}")))
            content = archive.read(f"{repo.split('/')[1]}-{commit}/{source}")
        else:
            content = get(f"https://raw.githubusercontent.com/{repo}/{commit}/{source}")
        pending[dest] = verified(mod, content, digest)
    for dest, data in pending.items():
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as f:
            f.write(data)
    print(f"Verified {len(spec['modules'])} Lean source files, fetched {len(pending)}.")


if __name__ == "__main__":
    main()
