"""Fail-closed audit of the exact Lean theorem reports (not an independent semantic oracle)."""
from pathlib import Path
import json,re,subprocess,sys
report=Path(sys.argv[1]).read_text()
output=Path(sys.argv[2]);output.unlink(missing_ok=True)
subprocess.run(['sha256sum','-c','specification.sha256'],check=True)
allowed={'propext','Classical.choice','Quot.sound'}
checks=json.loads(Path('scripts/audit-targets.json').read_text())
# The frozen manifest lists the challenge declarations. Require the diagrammatic
# interpretation in the corresponding audit rows as well.
bridges = {
    'S4': ['category', 'categorical_products', 'categorical_equalizers', 'hasFiniteLimits'],
    'S5': ['mono_iff_monic', 'categorical_exponentials', 'categorical_classifier'],
    'S6': ['categorical_nno'],
}
rows=[]
for k,(label,names) in checks.items():
    names = names + ['HUArrow.' + n for n in bridges.get(k, [])]
    for n in names:
        name='DESTHU.'+n
        pat=rf"['`]?{re.escape(name)}['`]?\s+depends on axioms:\s*\[([^\]]*)\]"
        found=re.search(pat,report,re.S)
        if found:
            deps={s.strip().strip("'`") for s in found[1].split(',') if s.strip()}
            if deps-allowed: raise SystemExit(f'{name}: unexpected axioms {deps-allowed}')
        elif not re.search(rf"['`]?{re.escape(name)}['`]?\s+does not depend on any axioms",report):
            raise SystemExit(f'Missing axiom report for {name}')
    rows.append(f'{k}\tPASS\t{label}\t'+ '; '.join(names))
output.write_text('check\tresult\tscope\tevidence\n'+'\n'.join(rows)+'\n')
print('All expected audit reports present and within the permitted axiom list.')
