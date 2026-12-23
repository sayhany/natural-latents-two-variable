"""Emit the 34-symbol instance of the two-price C++ proof, on stdout."""
from hashlib import sha256
from pathlib import Path
import sys

base = Path(__file__).resolve().parents[1] / 'packing' / 'verify.cpp'
data = base.read_bytes()
if sha256(data).hexdigest() != 'e5a4b618d596c170ccc5ab45a2c97b58a2794aee7f371318df7bbdf4532f2507':
    raise ValueError("unexpected template")
for old, new in [
    (b'N = 30', b'N = 34'),
    (b'r==12', b'r==13'),
    (b'p[12],g[12]', b'p[13],g[13]'),
    (b'tol=15000', b'tol=30000'),
    (b'for(int d=11', b'for(int d=12'),
    (b'all.size()==684', b'all.size()==845'),
]:
    if data.count(old)!=1:
        raise ValueError(old)
    data=data.replace(old,new)
if sha256(data).hexdigest() != 'c90ad40120d9b5f23a8eb1958f721b87b4a700ee4fc28651d7151a2c22862cda':
    raise ValueError("unexpected generated source")
sys.stdout.buffer.write(data)
