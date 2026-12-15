"""Rebuild only the pinned finite #460 dependency closure and audit its axioms."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PARENT=HERE.parent/'AcquisitionFixedPoint.lean'
PARENT_BLOB='8f72fe48981c6466fd41659726ad9fea33f56ea1'
EXPECTED={
    'CRTCoverShell': {
        'dvd_sub_iff_residue','common_prime_le_gap','prefix_iff_mask',
        'locked_box_replay','release_coordinate','prefixCost_congr',
        'low_cost_iff_mask','shell_low_cost_iff','small_safe','even_control',
        'odd_control','genuine_perturbation','zero_boundary',
        'harmonic_prefix_congr','harmonic_prefix_iff_mask',
        'harmonic_shell_low_cost_iff'},
    'SquareRootTail': {
        'mem_smallPrimes','prime_or_small_factor','composite_small_factor',
        'smallFactor_spec','coprime_small_factor_count',
        'selected_small_factor_count','square_tail_split',
        'selected_composite_tail_count','strict_square_boundary',
        'composite_positive_control'}
}
NAMESPACES={'CRTCoverShell':'Erdos460.Acquisition.CRTCover',
            'SquareRootTail':'Erdos460.Acquisition.SquareRootTail'}
ALLOWED={'propext','Classical.choice','Quot.sound'}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def run(args, **kwargs):
    done=subprocess.run(args,check=True,text=True,stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,**kwargs)
    print(done.stdout,end='',flush=True)
    return done.stdout


def audit(module, source, log):
    require(not re.search(r'\b(sorry|admit|sorryAx|native_decide)\b',source),
            module+': forbidden admission/evaluation token')
    require(not re.search(r'^\s*(axiom|constant)\s',source,re.M),
            module+': custom axiom declaration')
    declared=set(re.findall(r'^#print axioms (\w+)',source,re.M))
    require(declared==EXPECTED[module],module+': declaration audit mismatch')
    prefix=re.escape(NAMESPACES[module])+r'\.'
    rows=dict(re.findall(r"'"+prefix+r"(\w+)' depends on axioms: \[([^\]]*)\]",log))
    for name in re.findall(r"'"+prefix+r"(\w+)' does not depend on any axioms",log):
        rows[name]=''
    require(set(rows)==EXPECTED[module],module+': missing axiom receipt')
    for name,axioms in rows.items():
        used=set(filter(None,map(str.strip,axioms.split(','))))
        require(used<=ALLOWED,f'{module}.{name}: nonstandard axioms {used-ALLOWED}')
    print(f'AXIOM AUDIT PASS {module}: {len(rows)} declarations',flush=True)


def main():
    lean=os.environ.get('LEAN_BIN','lean')
    version=run([lean,'--version'])
    require('version 4.36.0,' in version and
            '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,
            'wrong Lean release or compiler commit')
    require(git_blob(PARENT.read_bytes())==PARENT_BLOB,'imported parent source changed')
    sources=[PARENT]+[HERE/(name+'.lean') for name in EXPECTED]
    for source in sources:
        data=source.read_bytes()
        print(f'SOURCE {source.name} blob={git_blob(data)} '
              f'sha256={hashlib.sha256(data).hexdigest()}',flush=True)
    with tempfile.TemporaryDirectory(prefix='erdos460-finite-') as directory:
        work=Path(directory)
        for source in sources:
            shutil.copyfile(source,work/source.name)
        env=dict(os.environ,LEAN_PATH=str(work))
        run([lean,'-DwarningAsError=true','-o','AcquisitionFixedPoint.olean',
             'AcquisitionFixedPoint.lean'],cwd=work,env=env)
        for module in EXPECTED:
            log=run([lean,'-DwarningAsError=true','-o',module+'.olean',module+'.lean'],
                    cwd=work,env=env)
            audit(module,(work/(module+'.lean')).read_text(),log)
    run([sys.executable,str(HERE/'replay.py')])
    run([sys.executable,'-O',str(HERE/'replay.py')])
    print('PASS fresh pinned build; 26 standard-axiom receipts; both independent replays',
          flush=True)


if __name__=='__main__':
    main()
