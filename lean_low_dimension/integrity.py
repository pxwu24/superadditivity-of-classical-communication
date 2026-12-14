"""Verify the release manifest with Python's standard library."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
lines=(root/'SHA256SUMS').read_text(encoding='utf8').splitlines()
for line in lines:
    digest,name=line.split('  ',1)
    p=(root/name).resolve()
    if not p.is_relative_to(root) or not p.is_file() or sha256(p.read_bytes()).hexdigest()!=digest:
        raise SystemExit('Failed manifest verification: '+name)
print('Integrity checked for',len(lines),'files.')
