"""Run from the result directory with python3 -B paper/build.py."""

from pathlib import Path
import argparse
import hashlib
import sys

sys.dont_write_bytecode = True

from layout import ROOT, render
import article  # register the pages
from verify import verify


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="compare in memory with the published PDF")
    parser.add_argument("--draft", type=Path, help="write a draft with layout diagnostics at this path")
    args = parser.parse_args()
    if args.check and args.draft:
        parser.error("choose --check or --draft")
    path = ROOT / "paper.pdf"
    if args.draft and path.resolve() == args.draft.resolve():
        parser.error("drafts need a separate destination")
    data = render(draft=bool(args.draft))
    print(len(data), "bytes", hashlib.sha256(data).hexdigest())
    if not args.draft:
        verify(data)
    if args.check:
        if data != path.read_bytes():
            raise SystemExit("the rebuilt paper differs")
        print("PASS identical paper")
    else:
        (args.draft or path).write_bytes(data)


if __name__ == "__main__":
    main()
