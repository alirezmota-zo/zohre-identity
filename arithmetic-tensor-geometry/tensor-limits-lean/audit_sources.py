"""Create reproducible Lean axiom queries for public source theorems."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
for subproject, package in [(root,'TensorLimits'),(root/'geometry','Geometry')]:
    files = sorted((subproject / package).glob('*.lean'))
    imports = ''.join(f'import {package}.{p.stem}\n' for p in files)
    (subproject / (package + '.lean')).write_text(imports)
    commands = [f'import {package}', '']
    for src in files:
        commands.append(f'-- {package}/{src.name}')
        ns = []
        for line in src.read_text().splitlines():
            if m := re.match(r'^namespace (\S+)',line):
                ns.append(m[1])
            elif ns and line.strip() == 'end '+ns[-1]:
                ns.pop()
            elif m := re.match(r'^(?:theorem|lemma) ([^\s:{(]+)',line):
                assert ns, line
                commands.append('#print axioms '+'.'.join([*ns, m[1]]))
        commands.append('')
    (subproject / 'Audit.lean').write_text('\n'.join(commands))
