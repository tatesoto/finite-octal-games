#!/usr/bin/env python3
"""Check hashes and replay all theorems in a clean Lean 4.36.0 directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--core", action="store_true",
                    help="compile the two explicit families and general results without Profile")
args = parser.parse_args()

root = Path(__file__).resolve().parent
modules = ['TapeStep', 'PartialCode', 'BinaryTable', 'Clocks', 'ClockCut', 'ClockGrid', 'ClockBoard', 'Octal', 'Prefix286', 'Tables286', 'Core286', 'Coverage286', 'NormalPlay', 'Theorem286', 'Consequences286', 'GuySmith', 'Outcome', 'Startup', 'Cover', 'MacroSteps', 'FiniteNames', 'SingleHead', 'StackCPU', 'StackSimulation', 'RegisterNames', 'StackBlocks', 'StackMemory', 'EffectiveBits', 'EffectiveFold', 'EffectivePair', 'EffectiveNat', 'EffectiveChain', 'DataCode', 'EffectiveSearch', 'ZipperStep', 'ZipperCompose', 'Observed', 'DataFold', 'DataList', 'StartupGame', 'ShortBG', 'Neighbors', 'Local', 'Pulses', 'Gates', 'Guard', 'Spectrum', 'Digits', 'FibonacciGap', 'FibonacciCount', 'DyadicCounts', 'FiniteWord', 'RawTransfer', 'EmitReady', 'RawArithmetic', 'SourceLookup', 'RawRules', 'RawOptions', 'RawGame', 'Quantifier', 'Ticker', 'Shadow', 'Silence', 'PartialLoad', 'PartialRun', 'SourceState', 'PackedPulse', 'Dynamic', 'GeomCarry', 'GeomSpace', 'GeomProject', 'GeomSidon', 'GeomModulo', 'GeomFill', 'GeomContacts', 'One17Base', 'One17Split', 'One17Rows', 'One17Supply', 'One17Shape', 'One17Fill', 'One17Miss', 'One17Sound', 'One17Outcome', 'One17Period', 'One17Labels', 'One17Rules', 'One17Sites', 'One17Pattern', 'One17Pair', 'One17Activation', 'One17Static', 'One17Wires', 'One17Incoming', 'One17Gates', 'One17Run', 'One17Terminals', 'One17Law', 'One17Sets', 'One17Wiring', 'One17Programs', 'One17Physical', 'One17Padding', 'One17Generic', 'One17LinkedDigit', 'One17Selection', 'GeomNet', 'GeomSignals', 'GeomMask', 'GeomPrefix', 'GeomGap', 'GeomSignalEP', 'GoldenGap', 'HeapDFA', 'Prefix466', 'Literal466', 'MarkedMachine', 'Variable', 'UnaryController', 'MarkedUnary', 'TapeGrid', 'MarkedBoard', 'MarkedEmit', 'MarkedGeometric', 'MarkedPatterns', 'TransducerSpec', 'TransducerRegister', 'TransducerHead', 'TransducerSearch', 'TransducerTotal', 'TransducerHierarchy', 'TransducerClass', 'MarkedDense', 'MarkedOff', 'MarkedPrescribe', 'OutcomeUpper', 'PairConsequences', 'PairCounts', 'ShiftRules', 'ShiftData286', 'ShiftLow286', 'ShiftCoverage286', 'ShiftTheorem286', 'ShiftConsequences', 'ShiftIndex', 'ShiftCounts286', 'ShiftPeaks', 'Tables466', 'ShiftRules466', 'ShiftData466', 'ShiftLow466', 'ShiftCoverage466', 'ShiftTheorem466', 'ShiftControls466', 'ShiftLoss466', 'ShiftConsequences466', 'ShiftCounts466', 'ShiftPeaks466', 'PaperStatements', 'Peaks', 'Ports', 'Rails', 'PortWords', 'PortCompile', 'PortClock', 'PortGrid', 'PortUniform', 'Series', 'SeriesMachine', 'SeriesComplete', 'SeriesGrammar', 'SeriesLanguage', 'SeriesStrict', 'SeriesTrace', 'SeriesWords', 'SeriesMaximal', 'Profile', 'FixedFollower', 'FixedSide', 'SparseLevels']
reports = ['Small286.validDigits', 'Small286.code_size', 'Small286.finite_initial', 'Small286.exact_word', 'Small286.unbounded', 'Small286.not_periodic', 'Small286.nonperiodic_outcomes', 'StopOctal.NormalPlay.position_mex', 'StopOctal.NormalPlay.single', 'Small286.bit0', 'Small286.bit1', 'Small286.bit2', 'Small286.printed_code', 'Small286.physical_formula', 'Small286.defects', 'Small286.physical_losses', 'Small286.running_max', 'Small286.nonperiodic_grundy', 'OctalGap.local_bound', 'OctalGap.count_list', 'OctalGap.fibonacci_lower_bound', 'OctalGap.integer_background', 'OctalGap.ordinary_bound', 'OctalGap.golden_lower_bound', 'HeapDFA.every_two', 'HeapDFA.equivalence', 'HeapDFA.singles', 'Small466.printed_code', 'Small466.code_size', 'PairConsequences.first_family', 'Small286.sg_exact_count', 'Small286.sg_log_count', 'Small286.pn_exact_count', 'Small286.pn_log_count', 'Shift286.exact_word', 'Shift286.unbounded', 'Shift286.nonperiodic_outcomes', 'Shift286.shifted_split', 'Shift286.displacement', 'Shift286.no_translation', 'Shift286.consequences', 'DyadicCounts.variable_logs', 'Shift286.sg_exact_count', 'Shift286.sg_log_count', 'Shift286.pn_exact_count', 'Shift286.pn_log_count', 'Shift286.running_max', 'Shift286.peak_log', 'Shift466.exact_word', 'Shift466.unbounded', 'Shift466.Controls.shadow', 'Shift466.Controls.max_five', 'Shift466.Controls.unchanged', 'Shift466.Controls.single_values', 'Shift466.Controls.one_wins', 'Shift466.Controls.both_cases', 'Shift466.losses', 'Shift466.exact_outcomes', 'Shift466.controls_all', 'Shift466.single_labels', 'Shift466.with_six', 'Shift466.singles_automaton', 'Shift466.displacement', 'Shift466.no_translation', 'Shift466.consequences', 'Shift466.sg_exact_count', 'Shift466.sg_log_count', 'Shift466.running_max', 'Shift466.peak_log', 'Shift286.physical_formula', 'Shift286.physical_losses', 'Shift466.physical_formula', 'Shift466.physical_losses', 'Small466.validDigits', 'Small466.finite_initial', 'Small466.bit0', 'Small466.bit1', 'Small466.bit2', 'Small286.peak_log', 'StopOctal.Profile.ep_bounded', 'StopOctal.Profile.ep_outcome', 'StopOctal.Profile.forward', 'StopOctal.Profile.subtraction', 'StopOctal.Profile.row_yes', 'StopOctal.Profile.row286', 'StopOctal.Profile.row286_family', 'StopOctal.Profile.row466', 'StopOctal.Profile.row466_family', 'StopOctal.Profile.adjacent', 'StopOctal.Profile.five', 'Shift286.finite_level', 'Shift286.indicator_tail', 'Shift286.indicator_nonperiodic', 'Shift286.fixed_sum', 'Shift466.finite_level', 'Shift466.indicator_tail', 'Shift466.indicator_nonperiodic', 'Shift466.fixed_sum', 'FixedFollower.Side.spec', 'FixedFollower.Side.equal', 'FixedFollower.Side.family286', 'FixedFollower.Side.family466', 'SparseLevels.excludes_progression', 'SparseLevels.level_criterion', 'SparseLevels.detectable']
expected = {'propext','Classical.choice','Quot.sound'}
required = {m+'.lean' for m in modules} | {'lean-toolchain','game286.octal','game466.octal','verify.py','README.md','THEOREMS.md'}
manifest = {}
for line in (root/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
    digest, name = line.split('  ',1)
    if name in manifest:
        raise SystemExit('Duplicate file in manifest: '+name)
    manifest[name] = digest
if set(manifest) != required:
    raise SystemExit('Manifest and required files differ')
for name in sorted(required):
    if hashlib.sha256((root/name).read_bytes()).hexdigest() != manifest[name]:
        raise SystemExit('File hash mismatch: '+name)
literal = re.search(r'^def code : String := "(0\.[0-7]{286})"$',
                    (root/'Consequences286.lean').read_text(encoding='utf-8'), re.M)
if not literal or (root/'game286.octal').read_bytes() != (literal.group(1)+'\n').encode('ascii'):
    raise SystemExit('Mismatch between the printed code and the Lean string literal')
print('Octal code SHA-256 (without LF):',hashlib.sha256(literal.group(1).encode('ascii')).hexdigest())
rows = re.findall(r'^def row(\d+) : String := "([0-7]+)"$',
                  (root/'Literal466.lean').read_text(encoding='utf-8'), re.M)
if [int(i) for i,_ in rows] != list(range(8)):
    raise SystemExit('Incomplete 466-digit literal')
second = '0.' + ''.join(row for _,row in rows)
if (root/'game466.octal').read_bytes() != (second+'\n').encode('ascii'):
    raise SystemExit('466 digits differ from the Lean literal')
print('Second code SHA-256 (without LF):',hashlib.sha256(second.encode('ascii')).hexdigest())
lean = shutil.which(os.environ.get('LEAN','lean'))
if not lean:
    raise SystemExit('Set LEAN to the path of the Lean 4.36.0 executable.')
lean = str(Path(lean).absolute())
with tempfile.TemporaryDirectory(prefix='counterexamples-') as d:
    dst = Path(d)
    shutil.copyfile(root/'lean-toolchain',dst/'lean-toolchain')
    env = dict(os.environ,LEAN_PATH=d)
    version = subprocess.check_output([lean,'--version'],cwd=d,text=True,env=env).strip()
    if 'version 4.36.0,' not in version:
        raise SystemExit('Expected Lean 4.36.0, got: '+version)
    print(version, flush=True)
    found = {}
    from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
    graph = {}
    for mod in modules:
        name = mod+'.lean'
        src = (root/name).read_text(encoding='utf-8')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',src):
            raise SystemExit('Forbidden token in '+name)
        deps = set(re.findall(r'^import (\w+)',src,re.M)) - {'Std','Init','Lean'}
        if not deps <= set(graph):
            raise SystemExit('Invalid topological order at '+name)
        graph[mod] = deps
    if args.core:
        needed = {"FixedSide", "SparseLevels", "Peaks", "HeapDFA"}
        for mod in reversed(modules):
            if mod in needed:
                needed.update(graph[mod])
        modules = [m for m in modules if m in needed]
        graph = {m: graph[m] for m in modules}
        reports = [r for r in reports if not r.startswith("StopOctal.Profile.")]
    for mod in modules:
        shutil.copyfile(root/(mod+".lean"), dst/(mod+".lean"))
    def run(mod):
        return subprocess.run([lean,'-j1','-o',mod+'.olean',mod+'.lean'],cwd=d,env=env,
                              capture_output=True,text=True,encoding='utf-8')
    results = {}
    jobs = {}
    pending = dict(graph)
    workers = max(1,int(os.environ.get('LEAN_JOBS','2')))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or jobs:
            for mod in list(pending):
                if pending[mod] <= set(results):
                    jobs[pool.submit(run,mod)] = mod
                    del pending[mod]
            if not jobs:
                raise SystemExit('Unresolved dependency')
            for task in wait(jobs,return_when=FIRST_COMPLETED).done:
                mod = jobs.pop(task)
                out = task.result()
                if out.returncode:
                    print(out.stdout,end='')
                    print(out.stderr,end='')
                    raise SystemExit(out.returncode)
                print('OK '+mod+'.lean',flush=True)
                results[mod] = out
    for mod in modules:
        out = results[mod]
        print(out.stdout,end='')
        print(out.stderr,end='')
        for target, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out.stdout):
            if target in found:
                raise SystemExit('Duplicate axiom report: '+target)
            found[target] = set(axioms.split(', '))
    if set(found) != set(reports):
        raise SystemExit('Axiom report mismatch: '+str(set(found)^set(reports)))
    for target in reports:
        if not found[target] or not found[target].issubset(expected):
            raise SystemExit('Unexpected dependencies: '+target+': '+str(found[target]))
    print(f'PASS: {len(modules)} Lean sources; {len(reports)} axiom reports use only standard Lean axioms.')
