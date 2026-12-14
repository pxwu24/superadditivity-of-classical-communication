"""Compare the regenerated report for the original certificate, including all hashes."""
import csv
import hashlib
from pathlib import Path
import sys

def main(path):
    raw=path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!='04c54d64cbe8f1af412c8c3aedf1a7f8b6559bf0c92bd0f1ce3368d5d83f3ac1':
        raise SystemExit('Sector report does not match the reference')
    rows=list(csv.DictReader(raw.decode('ascii').splitlines()))
    print('Exact report match for',len(rows),'sectors, dimension',
          sum(int(r['dimension']) for r in rows),'and peak component',
          max(int(r['max_residual_grid_units']) for r in rows),'grid units.')
if __name__=='__main__':
    if len(sys.argv)!=2: raise SystemExit('Usage: python compare.py reproduced.csv')
    main(Path(sys.argv[1]))
