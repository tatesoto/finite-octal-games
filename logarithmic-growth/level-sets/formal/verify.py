"""Self-contained replay with Lean 4.36.0 and Python 3.9 or later."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import os, re, shutil, subprocess

here = Path(__file__).resolve().parent
sources = {
    'Octal':'c9994384ca2b2692ad555e0b10f5292c07f5262cfd712bdbcacacd692f9c66fa',
    'NormalPlay':'5043039b085a410cab93febda258eeebabe0a37909304a0cab6b446124e2c2e5',
    'SparseLevels':'38ac630a0988171990af2fee724ab3a1483739610c920356a0dbeaf3664cdb64',
    'TwoSignals':'8893c94e74d7c5c6ddb59c5f60ba4263ac60534a0d228c86e78eb0bbc7c985a1',
    'ProbeCounts':'6337ee68eee04ce1bf280cfe4cdab2b9c53707b5fa58c78e46b435777517eda4',
}
expected = {'SparseLevels.'+s for s in ('excludes_progression','level_criterion','detectable')}
expected |= {'TwoSignals.'+s for s in ('sparse_windows','window','edge','crossing','away',
                                      'active_detected','two_detectable_levels','pair','two_fixed_heaps','compare_period','two_residues')}
allowed = {'propext','Classical.choice','Quot.sound'}
compiler = shutil.which(os.environ.get('LEAN','lean'))
if not compiler:
    raise SystemExit('Set LEAN to the path of Lean 4.36.0.')
compiler = str(Path(compiler).absolute())
with TemporaryDirectory(prefix='two-levels-') as temp:
    d = Path(temp)
    (d/'lean-toolchain').write_text('leanprover/lean4:v4.36.0\n',encoding='ascii')
    env = dict(os.environ,LEAN_PATH=temp)
    version = subprocess.check_output([compiler,'--version'],cwd=d,env=env,text=True)
    if 'version 4.36.0,' not in version:
        raise SystemExit('Expected Lean 4.36.0, got '+version)
    print(version.strip(),flush=True)
    reports = {}
    for name,h in sources.items():
        data = (here/(name+'.lean')).read_bytes()
        if sha256(data).hexdigest()!=h:
            raise SystemExit('Source differs: '+name)
        if re.search(rb'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',data):
            raise SystemExit('Unexpected source token: '+name)
        (d/(name+'.lean')).write_bytes(data)
        run = subprocess.run([compiler,'-j1','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
                             cwd=d,env=env,capture_output=True,text=True,encoding='utf-8')
        if run.returncode:
            raise SystemExit(run.stdout+run.stderr)
        print('OK '+name+'.lean',flush=True)
        print(run.stdout,end='')
        for theorem,axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",run.stdout):
            used = set(axs.split(', '))
            if theorem in reports or not used.issubset(allowed):
                raise SystemExit('Duplicate or invalid axiom check for '+theorem)
            reports[theorem] = used
    if set(reports)!=expected:
        raise SystemExit('Unexpected axiom names: '+str(set(reports)^expected))
    print('PASS: 5 Lean sources; 14 reports use only standard axioms.')

