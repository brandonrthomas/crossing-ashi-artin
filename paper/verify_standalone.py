#!/usr/bin/env python3
r"""Python standard-library static smoke test for the 99-module release.

Requires Python >= 3.11 (stdlib `tomllib`). Run as `python3 -B paper/verify_standalone.py`.

Checks:
0. No Python bytecode artifacts (`__pycache__/`, `*.pyc`, `*.pyo`) anywhere under
   the repository root (compiled bytecode embeds absolute host paths).
1. Toolchain (`leanprover/lean4:v4.37.0-rc2`); `lean/lakefile.toml` parsed with
   `tomllib` (`leanOptions.autoImplicit` and `leanOptions.relaxedAutoImplicit`
   are boolean `false`, no override anywhere in the file, exactly one `require`
   = Mathlib at the pinned rev); pinned Mathlib rev in `lake-manifest.json`;
   umbrella `Shtukas.lean` imports; closed local import graph; and absence of
   Lean escape hatches across all 99 modules under `lean/Shtukas/`, scanned
   after a fail-closed lexer blanks comments and string/char literals (raw
   strings and `«guillemet»` identifiers are lexed; unterminated constructs and
   string literals containing `{`, i.e. possible interpolation, are rejected).
2. Exact SHA-256 digests for all 99 Lean modules, `lean/Shtukas.lean`,
   `lean/lakefile.toml`, and `lean/lake-manifest.json` (the last three
   cross-checked against the digests recorded in `audits/AUDIT_SUMMARY.md`).
3. Every `\leanref{KEY}{SYM}` in `paper/unified_artin_proof.tex` resolves to a
   real non-private declaration in the module namespace of `KEY` (rejecting
   unknown keys outside the fixed external allowlist), with exact ordered
   citation parity in the HTML-comment-stripped `paper/unified_artin_proof.md`,
   plus the `replicated_comparison` / `Stage3fScalarBlockPresentation.lean`
   references in `paper/stage3f_collapsed_thm84.{tex,md}`.
4. Exact file set and SHA-256 digests of the 11 stage axiom transcripts in
   `audits/`, plus exact row counts, absence of `error:` lines,
   and standard-axiom subsets (`<= {propext, Classical.choice, Quot.sound}`)
   (`3,302` rows, `3,296` distinct names), plus a check that every cited Stage-3g
   (`N1`/`N2`), Tier-1 (`T0`-`T3`, `H1`-`H3`, `I1`-`I5`) and Tier-1 positivity
   (`W1`-`W8`) declaration has a standard-axiom row in the transcript of its batch.
5. Presence of repair and honest conditional-scope sentinels (including the
   Stage-3g host/transfer disclosures, the Tier-1 hypothesis-strength
   disclosures and the statements on positivity and priority) in comment-stripped
   `paper/unified_artin_proof.tex` and HTML-comment-stripped
   `paper/unified_artin_proof.md` and `README.md`; a sentence-local overclaim
   check (an unconditional-proof claim must be negated in its own sentence) over
   the README, audit summary, and both paper editions; and Markdown table
   pipe-count integrity in every Markdown file.
6. No local path and no internal development identifier (a run or agent label
   followed by its number) in any file name or in the text of any file of the
   checkout. Build directories are excepted, and so are the build outputs that
   LaTeX writes next to the paper source (the names that `.gitignore` lists
   under `paper/`), whose logs may name fonts or packages in a home directory.
7. Exact file set and SHA-256 digests (its `README.md` excepted) of the record
   `audits/openai_erh_closure/` of a build and kernel replay of modules of
   OpenAI's Lean library; the lines `REPLAY_OK` and
   `POST_REPLAY missing=0 [] type_mismatch=0 []` in its replay summary; and
   standard-axiom rows only (6 and 3) in its two outputs of `#print axioms`.
8. Presence of `paper/unified_artin_proof.pdf` as a PDF file. The file is not
   compared with the LaTeX source.

What this script does NOT do:
It does NOT run a Lean build, kernel replay, mathematical proof validation,
numerical verification, or LaTeX typesetting. See `audits/AUDIT_SUMMARY.md` for
the recorded cold-build and `Kernel.Environment.replay` evidence.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import sys
from pathlib import Path

try:
    import tomllib
except ModuleNotFoundError:  # pragma: no cover - Python < 3.11
    print("FAIL: Python >= 3.11 is required (stdlib tomllib)", file=sys.stderr)
    raise SystemExit(1)

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
SHTUKAS = LEAN / "Shtukas"
PAPER = ROOT / "paper"
AUDITS = ROOT / "audits"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.37.0-rc2"
EXPECTED_MATHLIB_REV = "9f5e3ee2890d150b4b0cd169c90365256c03287b"
EXPECTED_ROOT_SHA = "d9f273d2d5473540457f450aeaecd40b4fd2833e3b9abbf8c764259f991b9f65"
EXPECTED_LAKEFILE_SHA = "aaac4cfb1f6dc8282a87ec17fec6c6fd7d372285b6a7fd2f0e5657b2be2aa080"
EXPECTED_MANIFEST_SHA = "8cbed19b277918664e13e02d0d5d0093e05e849f130134851f16c75ee85c778e"
EXPECTED_MODULE_COUNT = 99

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL_REFS_ALLOWLIST = {("AL", "v746865"), ("O0", "NoCrossing")}

CITED_MODULES = {
    "A0": ("AlpogeStage1Spec", "Shtukas.AlpogeCore.Stage1"),
    "A1": ("Option4Stage1Adapter", "Shtukas.Option4"),
    "A2": ("Option4ScalarArtinGate", "Shtukas.Option4"),
    "B0": ("AlpogeStage2Flat", "Shtukas.AlpogeCore.Stage2"),
    "B1": ("Stage2WidthAndFlatAdapter", "Shtukas.Stage2"),
    "B2": ("Stage2HeightBridge", "Shtukas.Stage2"),
    "BM": ("TrackBScalarMean", "Shtukas.TrackB"),
    "BU": ("TrackBUnifiedBridge", "Shtukas.TrackB"),
    "S7": ("FrontAMinimalV746865Seven", "Shtukas.SevenField"),
    "S8": ("FrontAMinimalV746865", "Shtukas.FrontA"),
    "PC": ("FrontBPrimeCorrelation", "Shtukas.FrontB"),
    "EF": ("FrontBExplicitFormula", "Shtukas.FrontB"),
    "BO": ("FrontBBrauerOrderCore", "Shtukas.FrontB"),
    "QF": ("FrontBPhase4QuantizedArtinShortcut", "Shtukas.FrontB.Phase4"),
    "P1": ("Stage3aTwoSlotPacketBridge", "Shtukas.Stage3a"),
    "P2": ("Stage3aMinimalArtinHost", "Shtukas.Stage3a"),
    "J1": ("Stage3bJointNeutralRead", "Shtukas.Stage3b"),
    "J2": ("Stage3bFiniteWindowS3Prototype", "Shtukas.Stage3b"),
    "F1": ("Stage3cSingleRateFolding", "Shtukas.Stage3c"),
    "F2": ("Stage3cNonScalarAshiAndS3Gate", "Shtukas.Stage3c"),
    "D1": ("Stage3dComplementaryFiltration", "Shtukas.Stage3d"),
    "D2": ("Stage3dHarmonicPoleContradiction", "Shtukas.Stage3d"),
    "E1": ("Stage3eLandauLaplaceERH", "Shtukas.Stage3e"),
    "E2": ("Stage3eUnshiftedScalarCarry", "Shtukas.Stage3e"),
    "G1": ("Stage3fScalarBlockPresentation", "Shtukas.Stage3f"),
    "G2": ("Stage3fScalarBlockMinkowskiAndNeutral", "Shtukas.Stage3f"),
    "N1": ("Stage3gArtinEulerFactors", "Shtukas.Stage3g"),
    "N2": ("Stage3gArtinHostBridge", "Shtukas.Stage3g"),
    "T0": ("Tier1ShellInterface", "Shtukas.Tier1"),
    "T1": ("Tier1", "Shtukas.Tier1"),
    "T2": ("Tier1Concrete", "Shtukas.Tier1.Concrete"),
    "T3": ("Tier1Indicator", "Shtukas.Stage3i"),
    "H1": ("Stage3hZeta", "Shtukas.Stage3h"),
    "H2": ("Stage3hRouteAArtinGRH", "Shtukas.Stage3h"),
    "H3": ("Stage3hRouteALocation", "Shtukas.Stage3h"),
    "I1": ("Stage3iComparisonData", "Shtukas.Stage3i"),
    "I2": ("Stage3iFiniteListToEq4", "Shtukas.Stage3i"),
    "I3": ("Stage3iBVRandomizationToShell", "Shtukas.Stage3i"),
    "I4": ("Stage3iProfileSpace", "Shtukas.Stage3i"),
    "I5": ("Stage3iStepProfiles", "Shtukas.Stage3i"),
    "W1": ("Tier1PivotOverlap", "Shtukas.Tier1.PivotOverlap"),
    "W2": ("Tier1SlotOverlap", "Shtukas.Tier1.PivotOverlap"),
    "W3": ("Tier1EnergyAssembly", "Shtukas.Tier1.EnergyAssembly"),
    "W4": ("Tier1Correlation", "Shtukas.Tier1.Correlation"),
    "W5": ("Tier1GammaComparison", "Shtukas.Tier1.Concrete"),
    "W6": ("Tier1GammaForm", "Shtukas.Tier1.Concrete"),
    "W7": ("Tier1ContactForm", "Shtukas.Tier1.Concrete"),
    "W8": ("Tier1EnergyComparison", "Shtukas.Tier1.Concrete"),
}

PINNED_SHA = {
    "AlpogeStage1Spec.lean": "dbca2456fbb58cd07c8480fb25dbad93f95b8b428e634af4adfc88e94ee72218",
    "AlpogeStage2Flat.lean": "2b9ba55e7a89f21b78ed0d9f6c826b2258d05c053d5b9f6ffd4a47a6c22f5622",
    "AlpogeStage3Arakelov.lean": "11605562ec0e4d5efbc998644709ae9521fb2251daa8c6b8f08e4567ed84b0b5",
    "ArtinCriticalSignedBrauer.lean": "1ad7e374e10a39e4ce7fa1fc3835ae3e72f6cd90ec707492b4f384e46b7fa82e",
    "ArtinFlow.lean": "e916d9cddb83e3dc241268c76e0845dd72f4eb7422eb2ab51fdce6a6ee2e66af",
    "FrontAArithmeticPrune.lean": "ba036282200e31ca0a232cbb6459309f06c5fcb788f0e7c2e48ac53b71869aae",
    "FrontABoxCutsUncond.lean": "6851d08f35723c5bc8b37aaa88e4860ea6efdc29944453c18be44ddfce13641c",
    "FrontAConeMetric.lean": "fd978e9a621a5f5dddbd0fd7121214aa4cc1dc2e607abf4d5b5889a832d95b82",
    "FrontAConvAndCone.lean": "fdc53a8c9f65c020a59256080399f40595b91733da3dce33b39a622dfefa625b",
    "FrontACopyFlags.lean": "bcfe4a50bbde0917f87a6431b3b9f9a22eb60d1dbe0dde0bf189088fa8201b29",
    "FrontACutSum.lean": "320f376023dbd9bb6495a5ad853913e8f79de88942006b1dd1af8aa1cbbf5f84",
    "FrontAGaussianFixed.lean": "b7d9ec17c97053308b41ec5213a2eacf3b8e03d73702634527359e7f7e5912d1",
    "FrontAJointLaw.lean": "306623523543aebb43ae0d93782100f5cb7a0df4679cda55ed92d42d9bd3453c",
    "FrontAL2Metric.lean": "9abc694db521e274f98ac878c8e3e12c1a03080d5c28184d06e2634c2998a8fa",
    "FrontAMetricCN.lean": "e538297ee2a024d3a3874663a83afcab2c74d134da8f80cdc30e7183163452f8",
    "FrontAMinimalV746865.lean": "18a9310f05cc02745a852a166b4390699d44342b418757a6831b351ef684a4f9",
    "FrontAMinimalV746865Seven.lean": "c296fd1e5a156b70a3bc7081549b3d734e88851ec1e19d33b05e7006ba34d986",
    "FrontANormalReplay.lean": "43c9220fa253e82a08c79fa591033b88fff1937f940efea65fc7ea360c9a6783",
    "FrontARankGeometry.lean": "781aa986cb74a498e064822dcdaf5fcd2dc06a4ee66a24c088e54db261ef322c",
    "FrontASignedLayersAdd.lean": "35861d130e195f2e688ab5bb5a1f3fd2aa06b0e4a76c5a589f21acc5862cec0d",
    "FrontBArtinBridge.lean": "2f6109559d82db633641b123a1da4ca6826e5dc942f004f470c05f9afcc84262",
    "FrontBBrauerOrderCore.lean": "113a0d5f64a8231b681b1d89f856afd34391352e3dd57285f61350acbdf236e1",
    "FrontBExplicitFormula.lean": "f40bc3536386b383fbb513e10ac0e52e08a3df68c7f04e12354d83390cb01376",
    "FrontBGammaOrders.lean": "549296b50333c3b1a1ba0dab09b82a689e8eb358c7f705ce4f78fece9773e27f",
    "FrontBGroupPosDef.lean": "84befe4a8947ff023ed4bcef3fa7cd7a49aef8e17c1e2b9eabe71af461faa67c",
    "FrontBPhase4CellAveraging.lean": "344dd80daf2c71a2b51d9ff8d729b55c82598015537fd0b196cc4128183c04ff",
    "FrontBPhase4QuantizedArtinShortcut.lean": "47563d3fabe33ab0a30b596e54200e4ac2816d94b81aad9feb2b57361a3489d3",
    "FrontBPhase4ResiduePairing.lean": "5178ee1dfdbbb3532654b12fa50e9b7fc9dc7449571f1ee5c593901ab89a5b87",
    "FrontBPrimeCorrelation.lean": "5020396dd967613beca8fcd51c6f213e67e7171e7c0f23a8df560294c7eae9fc",
    "FrontBQuantizedThreshold.lean": "63f732d5f6dfe7d38c7c97a1ce1eead8a3a907a5643720acb316b7d144ff4d32",
    "FrontBTargetPacket.lean": "c4293f979c0859a06f29178791b5d70af9f04833fca821dfff5f30c2d8f3db96",
    "Option4ScalarArtinGate.lean": "2aa0f803daddc7bd538418c0ee9816f171a3ec8452398c516256e82e54cdfff9",
    "Option4Stage1Adapter.lean": "98bad93090989d5698e1c81de5e1a0022a822ed6b7b0b449e63b833187342c82",
    "PruningEquiv.lean": "6c2bb32c1e810d302b4ae1d2343d907c9fa2153b2ac69b24c103516264b846ca",
    "PruningLift.lean": "ec5fbf450054bf0de6ffea5b1aade03b4589b3cbfb1eb9822810182f2d97126c",
    "PruningPower.lean": "de3a9ffb9f11ec80ebf7c80a4cbfc3087c502e73ff922af8335beccc04ccaf53",
    "PruningScale.lean": "9f45a01cf38e1c8eade8c2b38d77b08bb70b82388c6f4cad0e723b0bfd90ba58",
    "PruningXorComplete.lean": "192b0b3251e61303e673d626295149a04a21f913b2c1b3292260a4c1f245c0a0",
    "Stage2HeightBridge.lean": "ead5f92ead06d96737b228a7a3eb487b758977132c1b949ffc0dbd97df470d84",
    "Stage2WidthAndFlatAdapter.lean": "efccb10ac0b2e5fcb0e6e8487b7554b227a46b1fbbf29fe8ec2ac7982f954e60",
    "Stage3aMinimalArtinHost.lean": "6ab2eddb700773e0d2ce963e9416279ee4ba8b596770d30431df7207287d4c23",
    "Stage3aTwoSlotPacketBridge.lean": "1fa4ef31e84ce203b4f28e18e3a5f06210532bbabdb881c767e7a3d9319d92a5",
    "Stage3bFiniteWindowS3Prototype.lean": "9d00abd95fa80b17fc06ac9d91beaad29969b4a7adb0da434cdaaab04e709dab",
    "Stage3bJointNeutralRead.lean": "46b35e1a86eaa0a19b01286d357e423e876d5bf35bc79e56f787f8fdcee76d48",
    "Stage3cNonScalarAshiAndS3Gate.lean": "7c48d751cb40df71dd6f755ccac6f37dda332e8a9456fbec0248310fc81d2130",
    "Stage3cSingleRateFolding.lean": "9fe40ef6800ae3bd130901c8705298f75954d79f03c96ebead220a4889e44e69",
    "Stage3dComplementaryFiltration.lean": "ec3f84d6a6a26e9f3df48d33cb2529f9192f70b991c847bedec675f6065168a1",
    "Stage3dHarmonicPoleContradiction.lean": "a0744b060818f2e1d75e0cb7753676da9f93ac84272a82bd7af16aabdb214d6c",
    "Stage3eLandauLaplaceERH.lean": "37a5d18f2db63642026e3faa6fce8dac0e5f6439ee706b8bc76c102f93abc28d",
    "Stage3eUnshiftedScalarCarry.lean": "dc14bc93fb952ac3abeff5796584c8b964aed874669e767cd3a8dc2a852bd555",
    "Stage3fScalarBlockMinkowskiAndNeutral.lean": "b857867ad7fa6c7c56b3b3c01b8a37930bc5c8ca8f49cce6da63f81f18969669",
    "Stage3fScalarBlockPresentation.lean": "5e0fae0997593acddda913134647afab704a52156705359533cdeea67c6759a0",
    "Stage3gArtinEulerFactors.lean": "bd92862507cdb0386f1e9525f9e2302d99bfb2a5c48f49f3dabb3a475b11f181",
    "Stage3gArtinHostBridge.lean": "35e298ec9bb664a4e3aca485e0b89311bdf6acd00fa8fc12a3946242aba2dfa1",
    "Stage3hBump.lean": "46a46cbe306a3ca875ce6496003c3ee2ad29b5baacbecf95dd7e78d328cb3047",
    "Stage3hCharAlgebra.lean": "b1597762f5141e7fd8b9be65649f84af2d6738bb6291f90e8d8d722ee66dc8a5",
    "Stage3hConvCorr.lean": "6faae241d60d3c2a037a3b5f012afe4980de57060b6c79212ebcf275d1d7f3ed",
    "Stage3hConvProfile.lean": "91023f519dc56b67726f9dfb81a9fe1774de76a99305c4f4e1a21ba897065741",
    "Stage3hLandau.lean": "992e9fb18bcb312f9d41645010937f99e8f26042d3eeb6829b1731929085997c",
    "Stage3hLaplaceTools.lean": "64e9e298d8529e2064d1ca22895d65c98ae0993a3784988cf654ad2711c67bfb",
    "Stage3hPhaseAverage.lean": "b953da9d3808d70e105faaa031c052281b8cb11f1d0f03d47564cd0a59aa5ab0",
    "Stage3hPrimeSum.lean": "7556e2e8056ea3f249855b0d44191b0a7f43d63aea7df7022c44e07325c930d9",
    "Stage3hRouteAArtinGRH.lean": "49a983a96bf2da5971eb9431a1db6a5b126124b5aff1d4f98b760ed27245ab82",
    "Stage3hRouteALimit.lean": "86a7c0d8bedaf466e7587eeea67263598c6e688f725700c72350e606c09b947f",
    "Stage3hRouteALocation.lean": "8afba80e5585198a3f389af177623f430f53a2bd03e0dd6b29ea856a7c856b4a",
    "Stage3hRouteAOrder.lean": "47673d6f5c4bf29aaf4d07b7a5303b3cbf969d6d0845b3b9c7931a3fb6f69423",
    "Stage3hRouteAResidue.lean": "bbaa375d13871e1faa436aa2975b9a8ddeaada868a3833b5a4bd334253afa442",
    "Stage3hTwoBump.lean": "9a36b1bce707b0e198154d0e9d111849b312d813cd787acbafcd0bd2c2188999",
    "Stage3hZeta.lean": "27e530afc5224b947bef0db1c7b4538a877c16150db8ed717875914ad99af5ab",
    "Stage3iArchBounds.lean": "b0502d69d5dda8c95a7141a8fb8dae8eb10f198c4c870986177e22782f4e7517",
    "Stage3iBVCells.lean": "013d4e585a0eba8413b81207245726af47e69c8c6c3f01c6083df8d392f3270c",
    "Stage3iBVExpectation.lean": "87b09cec5d969c8288fbad3523c55565fedbcc6cf61152bbe85b59ccc2e9f8fc",
    "Stage3iBVRandomProfile.lean": "974dba909b54c558ded796843bed3bd5841ada1b0c73c14f2b4fb577d8b3b71c",
    "Stage3iBVRandomizationToShell.lean": "90ec79a089034ab52d39a9602c9fe45c42db97eb97283bffd35a02ae072e6991",
    "Stage3iBVShellCells.lean": "2adeb4cb54d4b67ef14611f91e6aa609db8e978a4c94e11e35b0d720af518c4f",
    "Stage3iChainCopy.lean": "40c5baf350dd7d9e810ed291d4fa6ff05986775585a5dbff4543d3169ed8c884",
    "Stage3iChainReplication.lean": "04b5e7b7348b609aa41a3d70c97eec5b4ea768362be00360a7c3835822ca5e33",
    "Stage3iComparisonData.lean": "d56e109c0856c6533ee83ea5062410d052578dec2a52428f9ff639e925decb15",
    "Stage3iEq4Aux.lean": "ac4a947ff9f3dbf3da8cb8936959cc670e68ab1d561d5fcf255c9211e0247d17",
    "Stage3iFiniteListToEq4.lean": "98030bbc67994afed9398726d8dd4ccfb3e03c5b10177f9de35b1c316b967ef1",
    "Stage3iListEquationTwo.lean": "78ead546c18bc468a74c8fc49cff9fb489188fd3e0b4cf18f24c32c2c4d64a68",
    "Stage3iListLift.lean": "d57233ba5cf27d592c9a4c441604cd87f8b4387a4d6edd65ab6b89e556cf5c45",
    "Stage3iProfileCalculus.lean": "0e843a43f7659bb5198f4cf3de179e8722a2c89ed8290269dd8c327483018266",
    "Stage3iProfileSpace.lean": "961dbdce768671ad12f0b1ffa86acb7347e2d15bbbcc57879fb1e3668f61d3ac",
    "Stage3iStepProfiles.lean": "5fe06a9f1d9cdd51cecafd3c703689574a5168d10693753d99436afb25cd26cf",
    "Tier1.lean": "605881d4d668d401d82d966535f4f35fbd1d182eb258a2c37adc38cdf3155390",
    "Tier1Concrete.lean": "572710632173be07e94eb308049cddc8244d3db9d29afa80cad0ddf060b882e2",
    "Tier1ContactForm.lean": "6cd87a76c65f86269b7bfd56716d8979e1e7ae0b74c5c6e12e08cc6cdac92b93",
    "Tier1Correlation.lean": "3f8e015d1190f51de98f1ad47bc828abec1479a37950512db73a0c50c2e54104",
    "Tier1EnergyAssembly.lean": "0ccec30a4668c1fa6cd1abee1e6b820caf46126f6b1b7fd11923a9fbbf416730",
    "Tier1EnergyComparison.lean": "6726b762e83383d52b48c42fabdf8e14c0db4509cc62191aee8e8423d7971354",
    "Tier1GammaComparison.lean": "de51c27d374113d42897558fb4825e1b87af788d77d95ed6c4f9a91de0af2c60",
    "Tier1GammaForm.lean": "4ef39f7093ab6c56623d6352710454d1f281165910ad7aa5304c6bea5322ffd2",
    "Tier1Indicator.lean": "8cbd91e0aebff4635966c860e4c010a4d2e15210b54b8832431ace99d7078036",
    "Tier1PivotOverlap.lean": "6c309309036a2fd9796ad7e90346f353097a7ca91afb0637cf20c998319f4a09",
    "Tier1ShellInterface.lean": "eb4498ce4bbe875a4e278647b2b7679603b79a264f5e3c5d4270ae89013eb367",
    "Tier1SlotOverlap.lean": "c3d874612ad2b50af5c8baaeaad21785bcd95414887580304c6981c5a30043e6",
    "TrackBScalarMean.lean": "5355af7685a0e405ca6767d958d969ca168a8165a7a0667443f7ec56110de447",
    "TrackBUnifiedBridge.lean": "b1bc76716c1126e1d4c26505c0296fef5d7a66047f9b3f3b785a32c882bd50ab",
}

# (file name, exact matched-row count, SHA-256 of the transcript)
AXIOM_TRANSCRIPTS = [
    ("stage1_axioms.log", 148, "39618d8ed880c699e1603f5bd6cd945f962c848ee230fa9ac31a7f272af89a42"),
    ("stage2_axioms.log", 386, "fb22920d6c2c00e2aa9df3a1898f38f81d819f9c4942f8e50d47cb514d9fb278"),
    ("stage3a_axioms.log", 276, "3e097e6adf72232b0ea3761a5128b9794f1562791b516e590c954cd903f92a31"),
    ("stage3b_axioms.log", 274, "0e01b9a240e688e4a4202b437d0d6edfa75b74f3d631d83a2f28389fa8929ee9"),
    ("stage3c_axioms.log", 229, "afdbeae4881ddcd0a1ff091209f8661859c4ba6e0c63fd7393ed8746cd1711c3"),
    ("stage3d_axioms.log", 129, "ea7f68b1be1559f1ecc40395676dd58595bfe4826b59d3531e393ca724f74dbf"),
    ("stage3e_axioms.log", 169, "66e00c5abe33e13e040975918709963214d537b5143d3ea12984eaf7fc9b3321"),
    ("stage3f_axioms.log", 216, "08cbaa43cf5f298c5b5013abbb69f83a57a0d01f23b315a345a0ccb42d60ac4e"),
    ("stage3g_axioms.log", 244, "44d6816945fde9e187f0c6cc02fdfba2d5ccfbd14096d5853301b736b09fef76"),
    ("tier1_axioms.log", 1068, "bb4844adfd27cfd6ff1594fa28a61eb3166ba3946f642b0c6623999336f3d7cc"),
    ("tier1_positivity_axioms.log", 163, "9021dc216ae09302545001b809670a185dd23d03676d9a8392e409fb0a3dbfdb"),
]
EXPECTED_TRANSCRIPT_ROWS = 3302
EXPECTED_TRANSCRIPT_DISTINCT = 3296
# Cited keys whose declarations must appear in the named transcript with standard axioms.
STAGE3G_KEYS = ("N1", "N2")
STAGE3G_TRANSCRIPT = "stage3g_axioms.log"
TIER1_KEYS = ("T0", "T1", "T2", "T3", "H1", "H2", "H3", "I1", "I2", "I3", "I4", "I5")
TIER1_TRANSCRIPT = "tier1_axioms.log"
POSITIVITY_KEYS = ("W1", "W2", "W3", "W4", "W5", "W6", "W7", "W8")
POSITIVITY_TRANSCRIPT = "tier1_positivity_axioms.log"

# Record of a build and kernel replay of modules of OpenAI's Lean library (not part of this build).
RECORD_DIR = "openai_erh_closure"
RECORD_FILES = {
    "AxiomsCheck.lean": "952c77407939788d222c39d219d74f2358efe4cdae67a741adc76cf2f4a87b9e",
    "ProductTest.lean": "96b54acdbd1c967d47b07ae7082140b90b52ab47626db44357329653738a1eb2",
    "ProductTest.log": "f51b5aec247519ee03cda1dc984262266d9d6ec0cc6a4ca229cad3e460cf12a0",
    "analysis.log": "67a4e40be8812d05bb50e92ee9783c797702911a8bf1bbb888c386418d41cdbc",
    "analysis.py": "8ffeafc9dd99d30e177ddcb0f1a7e3568c1edd19eeb9e55580676bc2b12f51fe",
    "build.log": "fefc50d5c77897ecbaf23e4f9438d29ec1e1f538e50753073dd91958abd39fc5",
    "closure.log": "6e3004f4dcd7295359c08d3704013d664896e7a6ce759b82133c5e5f71498010",
    "lake-manifest.json": "f0536d9484cf10009251fbce1d4f0885717b70093aa22794bb6071ad17844aa3",
    "lakefile.toml": "83aa9e2497d83f929c6440761e81d7d3f428a8cd50ed27143038d078c7c67e18",
    "lean-toolchain": "d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b",
    "modules.txt": "fbf0f7ca239ae389c2bd8be1782b328f7299c6dd21be9b0aa4e4b4314c9df725",
    "oai_axioms.log": "fe63bc550823a4708c8c5df4c402dec89a2c75afd1f61e0cfc56e0b2b25ba991",
    "r.summary.txt": "dd6df23aefdadf9794404a0c0510e79c0471a98d060d83709861db3c3debc2f4",
}
# (file name, exact row count) of the outputs of `#print axioms` in the record
RECORD_AXIOM_OUTPUTS = (("oai_axioms.log", 6), ("ProductTest.log", 3))

AXIOM_LINE = re.compile(
    r"^'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", re.M
)

# Lean escape hatches and unsound/untrusted directives, matched on lexer-cleaned source.
FORBIDDEN_LEAN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|skipKernelTC|lcProof|implemented_by|addDecl"
    r"|unsafe|ofReduceBool|ofReduceNat|trustCompiler|stop)\b"
    r"|@\[[^\]]*extern"
    r"|\battribute\s*\[[^\]]*extern"
    r"|\bdecide\s*\+native\b"
    r"|native\s*:=\s*true"
    r"|debug\.byAsSorry"
    r"|\b(?:relaxedAutoImplicit|autoImplicit)\s+true\b"
    r"|^\s*#exit\b",
    re.M,
)

# Local paths and internal development identifiers that a public checkout must not contain.
# The alternatives are assembled from pieces so that this file does not match itself.
INTERNAL_MARKERS = re.compile(
    r"run[ _-]?\d{3}"
    r"|(?:neon|sol|opus|astra|fable|sonnet|haiku|codex|gemini|audit|agent)[ _-]?\d{2,3}(?!\d)"
    + "|/" + "home/" + "|/" + "tmp/" + r"|\." + r"sbx\b" + "|file" + ":///",
    re.I,
)
SCAN_SKIP_DIRS = {".git", ".lake", ".toolchain"}
# LaTeX build outputs directly in paper/; the same names as in .gitignore.
LATEX_OUTPUT_SUFFIXES = (".aux", ".bbl", ".blg", ".fdb_latexmk", ".fls", ".log", ".out", ".synctex.gz", ".toc")

# Overclaims that must be explicitly negated within their own sentence.
OVERCLAIM = re.compile(r"proves\s+Artin.*unconditionally|unconditional\s+(?:Lean\s+)?proof", re.I)
NEGATION = re.compile(r"\b(?:not|no)\b", re.I)


def fail(msg: str) -> None:
    print(f"FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)


class LeanLexError(ValueError):
    """Raised when the static Lean lexer cannot classify the source unambiguously."""


_RAW_STRING_START = re.compile(r'r(#*)"')


def _blank(segment: str) -> str:
    return "".join("\n" if ch == "\n" else " " for ch in segment)


def _continues_identifier(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?.»"


def strip_lean_comments_and_strings(text: str) -> str:
    """Blank Lean comments and string/char literal contents, keeping code (incl. «identifiers»).

    Fails closed with LeanLexError on unterminated block comments, strings, raw strings or
    «identifiers», and on ordinary string literals containing `{` (possible `s!`/`m!`/
    `throwError` interpolation, which this scanner deliberately does not model).
    """
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if depth:
                raise LeanLexError(f"unterminated block comment at line {text.count(chr(10), 0, i) + 1}")
            out.append(_blank(text[i:j]))
            i = j
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(_blank(text[i:j]))
            i = j
        elif ch == "«":
            # Escaped identifier: copied verbatim (its contents never open strings or comments).
            j = text.find("»", i + 1)
            if j < 0:
                raise LeanLexError(f"unterminated «identifier» at line {text.count(chr(10), 0, i) + 1}")
            out.append(text[i : j + 1])
            i = j + 1
        elif ch == "'":
            # Char literals such as '"', '\'' or '«' must not open strings/identifiers.
            if i + 2 < n and text[i + 1] != "\\" and text[i + 2] == "'":
                out.append("   ")
                i += 3
            elif i + 3 < n and text[i + 1] == "\\" and text[i + 3] == "'":
                out.append("    ")
                i += 4
            else:
                out.append("'")
                i += 1
        elif ch == "r" and (i == 0 or not _continues_identifier(text[i - 1])) and _RAW_STRING_START.match(text, i):
            m = _RAW_STRING_START.match(text, i)
            terminator = '"' + m.group(1)
            j = text.find(terminator, m.end())
            if j < 0:
                raise LeanLexError(f"unterminated raw string at line {text.count(chr(10), 0, i) + 1}")
            out.append(_blank(text[i : j + len(terminator)]))
            i = j + len(terminator)
        elif ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise LeanLexError(f"unterminated string literal at line {text.count(chr(10), 0, i) + 1}")
            if "{" in text[i + 1 : j]:
                raise LeanLexError(
                    f"string literal containing '{{' (possible interpolation) at line {text.count(chr(10), 0, i) + 1}"
                )
            out.append('"' + _blank(text[i + 1 : j]) + '"')
            i = j + 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_html_comments(text: str) -> str:
    """Remove GFM-invisible HTML comments (an unterminated `<!--` hides the rest of the file)."""
    return re.sub(r"<!--.*?(?:-->|\Z)", "", text, flags=re.S)


def find_bytecode_artifacts(root: Path) -> list[str]:
    hits = []
    for dirpath, dirnames, filenames in os.walk(root):
        for d in dirnames:
            if d == "__pycache__":
                hits.append(os.path.relpath(os.path.join(dirpath, d), root) + "/")
        for f in filenames:
            if f.endswith((".pyc", ".pyo")):
                hits.append(os.path.relpath(os.path.join(dirpath, f), root))
    return sorted(hits)


def find_internal_markers(root: Path) -> list[str]:
    """File names and text lines under `root` that match INTERNAL_MARKERS (build dirs skipped)."""
    hits = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in SCAN_SKIP_DIRS)
        for d in dirnames:
            if INTERNAL_MARKERS.search(d):
                hits.append(os.path.relpath(os.path.join(dirpath, d), root) + "/")
        for f in sorted(filenames):
            path = os.path.join(dirpath, f)
            rel = os.path.relpath(path, root)
            if os.path.dirname(rel) == "paper" and f.endswith(LATEX_OUTPUT_SUFFIXES):
                continue  # written by a LaTeX run; never part of the repository
            if INTERNAL_MARKERS.search(f):
                hits.append(rel)
            try:
                text = Path(path).read_text(encoding="utf-8")
            except (UnicodeDecodeError, OSError):
                continue  # not a text file
            for lineno, line in enumerate(text.splitlines(), 1):
                m = INTERNAL_MARKERS.search(line)
                if m:
                    hits.append(f"{rel}:{lineno}: {m.group(0)!r}")
    return hits


def check_lakefile(lakefile_text: str) -> None:
    try:
        lake = tomllib.loads(lakefile_text)
    except tomllib.TOMLDecodeError as exc:
        fail(f"lean/lakefile.toml is not valid TOML: {exc}")
    opts = lake.get("leanOptions")
    if not isinstance(opts, dict):
        fail("lean/lakefile.toml has no [leanOptions] table")
    for key in ("autoImplicit", "relaxedAutoImplicit"):
        if opts.get(key) is not False:
            fail(f"lean/lakefile.toml leanOptions.{key} must be boolean false, got {opts.get(key)!r}")

    def walk(node: object, path: str) -> None:
        if isinstance(node, dict):
            for k, v in node.items():
                if k in ("autoImplicit", "relaxedAutoImplicit") and v is not False:
                    fail(f"lean/lakefile.toml overrides {path}{k} = {v!r}")
                walk(v, f"{path}{k}.")
        elif isinstance(node, list):
            for idx, v in enumerate(node):
                walk(v, f"{path}[{idx}].")
        elif isinstance(node, str) and re.search(r"(?:relaxedAutoImplicit|autoImplicit)\s*=\s*true", node, re.I):
            fail(f"lean/lakefile.toml enables auto-implicits via {path.rstrip('.')} = {node!r}")

    walk(lake, "")
    requires = lake.get("require", [])
    if (
        not isinstance(requires, list)
        or len(requires) != 1
        or requires[0].get("name") != "mathlib"
        or requires[0].get("scope") != "leanprover-community"
        or requires[0].get("rev") != EXPECTED_MATHLIB_REV
    ):
        fail(f"lean/lakefile.toml must require exactly leanprover-community/mathlib at rev {EXPECTED_MATHLIB_REV}")


def check_overclaims(text: str, label: str) -> None:
    """Reject an unnegated overclaim on any line (line-local) or in any sentence (sentence-local)."""
    for lineno, line in enumerate(text.splitlines(), 1):
        for unit in [line] + re.split(r"(?<=[.!?])\s+", line):
            if OVERCLAIM.search(unit) and not NEGATION.search(unit):
                fail(f"{label} line {lineno} appears to overclaim an unconditional proof: {unit.strip()[:160]!r}")


def strip_tex_comments(text: str) -> str:
    out = []
    for line in text.splitlines():
        res = []
        i = 0
        while i < len(line):
            if line[i] == "\\" and i + 1 < len(line):
                res.append(line[i : i + 2])
                i += 2
            elif line[i] == "%":
                break
            else:
                res.append(line[i])
                i += 1
        out.append("".join(res))
    return "\n".join(out)


def index_declarations(text: str) -> set[str]:
    """Return full namespace-qualified non-private declaration names only."""
    clean = strip_lean_comments_and_strings(text)
    scope_stack: list[tuple[str, list[str]]] = []
    decls: set[str] = set()
    decl_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|protected)\s+)*"
        r"(theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z0-9_'.₀-₉]+)"
    )
    for line in clean.splitlines():
        if re.match(r"^\s*private\b", line):
            continue
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", line)
        if m_ns:
            scope_stack.append(("ns", m_ns.group(1).split(".")))
            continue
        m_sec = re.match(r"^\s*section(?:\s+([A-Za-z0-9_.]+))?\s*$", line)
        if m_sec:
            scope_stack.append(("sec", m_sec.group(1).split(".") if m_sec.group(1) else []))
            continue
        m_end = re.match(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?\s*$", line)
        if m_end and scope_stack:
            if m_end.group(1):
                parts = m_end.group(1).split(".")
                for idx in range(len(scope_stack) - 1, -1, -1):
                    if scope_stack[idx][1] == parts:
                        del scope_stack[idx:]
                        break
            else:
                scope_stack.pop()
            continue
        m_decl = decl_re.match(line)
        if m_decl:
            name = m_decl.group(2)
            prefix = [p for kind, seg in scope_stack if kind == "ns" for p in seg]
            full = ".".join(prefix + [name])
            decls.add(full)
    return decls


def check_gfm_tables(md_text: str, label: str) -> None:
    lines = md_text.splitlines()
    i = 0
    while i < len(lines):
        if lines[i].startswith("|") and i + 1 < len(lines) and re.match(r"^\|[-:|\s]+\|\s*$", lines[i + 1]):
            cols = len(re.findall(r"(?<!\\)\|", lines[i]))
            j = i
            while j < len(lines) and lines[j].startswith("|"):
                c = len(re.findall(r"(?<!\\)\|", lines[j]))
                if c != cols:
                    fail(f"GFM table pipe mismatch in {label} line {j + 1}: expected {cols}, got {c}")
                j += 1
            i = j
        else:
            i += 1


def main() -> int:
    # 0. No compiled Python bytecode anywhere in the checkout (it embeds absolute host paths)
    artifacts = find_bytecode_artifacts(ROOT)
    if artifacts:
        fail(
            f"Python bytecode artifacts present ({len(artifacts)}): {', '.join(artifacts[:5])}; "
            "delete them and run with `python3 -B`"
        )
    print("PASS no Python bytecode artifacts (__pycache__/, *.pyc, *.pyo) anywhere under the repository root")

    # 1. Toolchain, Lake/Mathlib pins, and Lean spine inventory
    tc = (LEAN / "lean-toolchain").read_text(encoding="utf-8").strip()
    if tc != EXPECTED_TOOLCHAIN:
        fail(f"unexpected toolchain: {tc}")

    lakefile_bytes = (LEAN / "lakefile.toml").read_bytes()
    check_lakefile(lakefile_bytes.decode("utf-8"))

    manifest = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_pkgs = [p for p in manifest.get("packages", []) if p.get("name") == "mathlib"]
    if len(mathlib_pkgs) != 1 or mathlib_pkgs[0].get("rev") != EXPECTED_MATHLIB_REV:
        fail("mathlib rev mismatch in lean/lake-manifest.json")

    lean_files = sorted(SHTUKAS.glob("*.lean"))
    if len(lean_files) != EXPECTED_MODULE_COUNT:
        fail(f"expected {EXPECTED_MODULE_COUNT} minimal-spine Lean modules, found {len(lean_files)}")

    root_bytes = (LEAN / "Shtukas.lean").read_bytes()
    root_sha = hashlib.sha256(root_bytes).hexdigest()
    if root_sha != EXPECTED_ROOT_SHA:
        fail(f"sha256 drift in lean/Shtukas.lean: {root_sha} != {EXPECTED_ROOT_SHA}")

    root_imports = re.findall(
        r"^public import Shtukas\.([A-Za-z0-9_]+)\s*$",
        root_bytes.decode("utf-8"),
        re.M,
    )
    if set(root_imports) != {p.stem for p in lean_files} or len(root_imports) != EXPECTED_MODULE_COUNT:
        fail(f"lean/Shtukas.lean import set does not match the {EXPECTED_MODULE_COUNT} modules in lean/Shtukas/")

    stem_set = {p.stem for p in lean_files}
    for p in lean_files:
        txt = p.read_text(encoding="utf-8")
        for imp in re.findall(r"^(?:public\s+)?import\s+Shtukas\.([A-Za-z0-9_]+)", txt, re.M):
            if imp not in stem_set:
                fail(f"{p.name} imports missing module Shtukas.{imp}")
        try:
            cleaned = strip_lean_comments_and_strings(txt)
        except LeanLexError as exc:
            fail(f"fail-closed Lean lexer rejected {p.name}: {exc}")
        hit = FORBIDDEN_LEAN.search(cleaned)
        if hit:
            fail(f"forbidden token/directive '{hit.group(0).strip()}' in {p.name}")

    print(
        f"PASS Lean spine: {EXPECTED_MODULE_COUNT} self-contained modules, closed imports, tomllib-checked Lake options and "
        f"Mathlib pins, 0 forbidden patterns after fail-closed lexing ({tc})"
    )

    # 2. Pinned SHA-256 digests for all 99 Lean modules, the umbrella root, and the Lake files
    if set(PINNED_SHA.keys()) != {p.name for p in lean_files}:
        fail(f"PINNED_SHA key set does not match the {EXPECTED_MODULE_COUNT} modules in lean/Shtukas/")
    for fname, expected in PINNED_SHA.items():
        got = hashlib.sha256((SHTUKAS / fname).read_bytes()).hexdigest()
        if got != expected:
            fail(f"sha256 drift in {fname}: {got} != {expected}")
    lake_pins = {
        "lakefile.toml": (hashlib.sha256(lakefile_bytes).hexdigest(), EXPECTED_LAKEFILE_SHA),
        "lake-manifest.json": (hashlib.sha256((LEAN / "lake-manifest.json").read_bytes()).hexdigest(), EXPECTED_MANIFEST_SHA),
        "Shtukas.lean": (root_sha, EXPECTED_ROOT_SHA),
    }
    for fname, (got, expected) in lake_pins.items():
        if got != expected:
            fail(f"sha256 drift in lean/{fname}: {got} != {expected}")
    audit_summary = (AUDITS / "AUDIT_SUMMARY.md").read_text(encoding="utf-8")
    recorded = dict(re.findall(r"\*\*SHA-256 \(`lean/([^`]+)`\):\*\* `([0-9a-f]{64})`", audit_summary))
    if recorded != {fname: expected for fname, (_, expected) in lake_pins.items()}:
        fail("audits/AUDIT_SUMMARY.md SHA-256 records for lean/{lakefile.toml,lake-manifest.json,Shtukas.lean} do not match the pins")
    print(
        f"PASS pinned SHA-256 digests: {len(PINNED_SHA)}/{len(PINNED_SHA)} Lean modules + Shtukas.lean + "
        "lakefile.toml + lake-manifest.json match (and match audits/AUDIT_SUMMARY.md)"
    )

    # 3. Paper declaration citations (TeX, Markdown parity, and companion)
    tex_raw = (PAPER / "unified_artin_proof.tex").read_text(encoding="utf-8")
    tex = strip_tex_comments(tex_raw)
    md_raw = (PAPER / "unified_artin_proof.md").read_text(encoding="utf-8")
    md = strip_html_comments(md_raw)
    indexes = {}
    for key, (mod_stem, _) in CITED_MODULES.items():
        indexes[key] = index_declarations((SHTUKAS / f"{mod_stem}.lean").read_text(encoding="utf-8"))

    refs = re.findall(r"\\leanref\{([A-Z0-9]+)\}\{([^}]+)\}", tex)
    in_repo_pairs = []
    qualified_names = set()
    for k, sym in refs:
        if (k, sym) in EXTERNAL_REFS_ALLOWLIST:
            continue
        if k not in CITED_MODULES:
            fail(f"unknown citation key \\leanref{{{k}}}{{{sym}}}")
        ns = CITED_MODULES[k][1]
        cand = sym if sym.startswith("Shtukas.") else f"{ns}.{sym}"
        if cand not in indexes[k]:
            fail(f"unresolved citation \\leanref{{{k}}}{{{sym}}} (expected {cand}) in Shtukas.{CITED_MODULES[k][0]}")
        in_repo_pairs.append((k, sym))
        qualified_names.add((k, cand))

    # Exact ordered Markdown citation parity
    md_refs = [(k, sym) for sym, k in re.findall(r"`([^`]+)` \[([A-Z0-9]+)\]\(#mod-\2\)", md)]
    if md_refs != refs:
        fail(f"Markdown/TeX Lean citation parity mismatch: TeX has {len(refs)}, MD has {len(md_refs)}")

    # Companion Lean reference check (declaration and its source module, both resolved in G1)
    ctex_raw = (PAPER / "stage3f_collapsed_thm84.tex").read_text(encoding="utf-8")
    ctex = strip_tex_comments(ctex_raw)
    cmd_raw = (PAPER / "stage3f_collapsed_thm84.md").read_text(encoding="utf-8")
    cmd = strip_html_comments(cmd_raw)
    g1_file = f"{CITED_MODULES['G1'][0]}.lean"
    if g1_file != "Stage3fScalarBlockPresentation.lean" or not (SHTUKAS / g1_file).is_file():
        fail(f"companion source module {g1_file} is not the G1 module in lean/Shtukas/")
    if "Shtukas.Stage3f.replicated_comparison" not in indexes["G1"]:
        fail("companion reference replicated_comparison unresolved in G1")
    for label, ctxt in (("companion TeX", ctex), ("companion MD", cmd)):
        flat = ctxt.replace(r"\_", "_")
        for needle in ("replicated_comparison", g1_file):
            if needle not in flat:
                fail(f"missing expected {needle} reference in {label}")

    distinct_pairs = set(in_repo_pairs)
    print(
        f"PASS paper Lean citations: {len(distinct_pairs)} distinct in-repo (key, spelling) pairs "
        f"({len(qualified_names)} distinct qualified names, {len(in_repo_pairs)} in-repo + "
        f"{len(refs) - len(in_repo_pairs)} external = {len(refs)} total occurrences) "
        f"across {len(CITED_MODULES)} cited modules; TeX/MD parity exact"
    )

    # 4. Recorded stage axiom transcripts
    present_logs = {p.name for p in AUDITS.glob("*_axioms.log")}
    if present_logs != {fname for fname, _, _ in AXIOM_TRANSCRIPTS}:
        fail(f"audits/ transcript set mismatch: {sorted(present_logs ^ {f for f, _, _ in AXIOM_TRANSCRIPTS})}")
    total_entries = 0
    distinct_names = set()
    transcript_rows: dict[str, dict[str, set[str]]] = {}
    for fname, expected_count, expected_sha in AXIOM_TRANSCRIPTS:
        raw = (AUDITS / fname).read_bytes()
        got_sha = hashlib.sha256(raw).hexdigest()
        if got_sha != expected_sha:
            fail(f"sha256 drift in audits/{fname}: {got_sha} != {expected_sha}")
        txt = raw.decode("utf-8")
        if re.search(r"(?im)^.*\berror:", txt):
            fail(f"raw error line found in {fname}")
        rows = AXIOM_LINE.findall(txt)
        if len(rows) != expected_count or len({n for n, _ in rows}) != expected_count:
            fail(f"axiom count mismatch in {fname}: got {len(rows)}, expected {expected_count}")
        transcript_rows[fname] = {}
        for name, ax_str in rows:
            ax_set = {x.strip() for x in ax_str.split(",") if x.strip()}
            if not ax_set <= ALLOWED_AXIOMS:
                fail(f"non-standard axiom in {fname} for {name}: {ax_set}")
            distinct_names.add(name)
            transcript_rows[fname][name] = ax_set
        total_entries += expected_count
    if total_entries != EXPECTED_TRANSCRIPT_ROWS or len(distinct_names) != EXPECTED_TRANSCRIPT_DISTINCT:
        fail(
            f"transcript totals {total_entries} rows / {len(distinct_names)} distinct names != "
            f"{EXPECTED_TRANSCRIPT_ROWS} / {EXPECTED_TRANSCRIPT_DISTINCT}"
        )
    stage3g_cited = sorted({cand for k, cand in qualified_names if k in STAGE3G_KEYS})
    if not stage3g_cited:
        fail("no Stage-3g (N1/N2) citations found in the paper")
    for cand in stage3g_cited:
        if cand not in transcript_rows[STAGE3G_TRANSCRIPT]:
            fail(f"cited Stage-3g declaration {cand} has no row in audits/{STAGE3G_TRANSCRIPT}")
    tier1_cited = sorted({cand for k, cand in qualified_names if k in TIER1_KEYS})
    if not tier1_cited:
        fail("no Tier-1 citations found in the paper")
    for cand in tier1_cited:
        if cand not in transcript_rows[TIER1_TRANSCRIPT]:
            fail(f"cited Tier-1 declaration {cand} has no row in audits/{TIER1_TRANSCRIPT}")
    positivity_cited = sorted({cand for k, cand in qualified_names if k in POSITIVITY_KEYS})
    if not positivity_cited:
        fail("no Tier-1 positivity (W1-W8) citations found in the paper")
    for cand in positivity_cited:
        if cand not in transcript_rows[POSITIVITY_TRANSCRIPT]:
            fail(f"cited positivity declaration {cand} has no row in audits/{POSITIVITY_TRANSCRIPT}")
    print(
        f"PASS recorded stage axiom transcripts: {len(AXIOM_TRANSCRIPTS)}/{len(AXIOM_TRANSCRIPTS)} SHA-256 pins, "
        f"{total_entries} rows ({len(distinct_names)} distinct names), 0 error lines, "
        f"all <= {{propext, Classical.choice, Quot.sound}}; {len(stage3g_cited)}/{len(stage3g_cited)} cited "
        f"Stage-3g declarations recorded in {STAGE3G_TRANSCRIPT}; {len(tier1_cited)}/{len(tier1_cited)} cited "
        f"Tier-1 declarations recorded in {TIER1_TRANSCRIPT}; {len(positivity_cited)}/{len(positivity_cited)} "
        f"cited positivity declarations recorded in {POSITIVITY_TRANSCRIPT}"
    )

    # 5. Repair, honest-boundary sentinels, and Markdown table integrity
    readme_raw = (ROOT / "README.md").read_text(encoding="utf-8")
    readme = strip_html_comments(readme_raw)
    for label, txt in (("TeX", tex), ("Markdown", md)):
        for marker in (
            "probe_metric_obstruction",
            "conductor_individual_counterexample",
            "conductor_cost_repaired",
            "carry_self_energy_tendsto_zero",
            "scalar_minkowski",
            "does not claim an unconditional Lean proof",
            "neither cyclotomic fiber averaging",
            "Baiying Liu",
            "ShellQuadrature",
            "Stage3dRationalHost",
            "regularizedArtinGRH_of_stage3d",
            "Neither theorem constructs the host",
            "no Lean derivation of the remaining analytic fields",
            "does not reduce the Riemann hypothesis to a weaker statement",
            "None is constructed in Lean",
            "We have not verified the proof of",
            "They do not prove that positivity",
            "we claim no priority",
            "These reports are informal evaluations and not verifications",
            "the rest is a written proof and is not formalized",
            "The mathematics has not been evaluated by a human",
        ):
            if marker not in txt:
                fail(f"missing sentinel '{marker}' in {label}")

    for marker in (
        "Lean proves selected implications, not Theorem 1.1",
        "does **not** claim an unconditional Lean proof",
        "Baiying Liu",
        "Stage3dRationalHost",
        "regularizedArtinGRH_of_stage3d",
        "Lean does not construct these inputs",
        "The positivity itself is not proved",
        "we claim no priority",
        "does not prove the Riemann hypothesis or Artin's conjecture",
        "The mathematics has not been evaluated by a human",
        "This project is not affiliated with OpenAI",
        "These reports are informal evaluations and not verifications",
    ):
        if marker not in readme:
            fail(f"missing honesty sentinel '{marker}' in README.md")

    # Overclaims are checked on the raw sources (hidden claims) and on the comment-stripped
    # sources (a negation hidden in a comment does not count).
    audit_md = strip_html_comments(audit_summary)
    for label, raw_txt, visible_txt in (
        ("README.md", readme_raw, readme),
        ("audits/AUDIT_SUMMARY.md", audit_summary, audit_md),
        ("paper/unified_artin_proof.md", md_raw, md),
        ("paper/unified_artin_proof.tex", tex_raw, tex),
        ("paper/stage3f_collapsed_thm84.md", cmd_raw, cmd),
        ("paper/stage3f_collapsed_thm84.tex", ctex_raw, ctex),
    ):
        check_overclaims(raw_txt, label)
        check_overclaims(visible_txt, label)

    for label, txt in (
        ("README.md", readme),
        ("audits/AUDIT_SUMMARY.md", audit_md),
        ("paper/unified_artin_proof.md", md),
        ("paper/stage3f_collapsed_thm84.md", cmd),
    ):
        check_gfm_tables(txt, label)

    print(
        "PASS repair/honesty sentinels (comment-stripped TeX, MD, README), line- and sentence-local "
        "overclaim checks (6 documents), and GFM table pipe checks (4 Markdown files)"
    )
    # 6. No local paths or internal development identifiers anywhere in the checkout
    markers = find_internal_markers(ROOT)
    if markers:
        fail(f"internal identifiers or local paths present ({len(markers)}): " + "; ".join(markers[:5]))
    print("PASS no local paths and no internal run or agent identifiers in file names or file contents")

    # 7. Record of the build and kernel replay of modules of OpenAI's Lean library
    record = AUDITS / RECORD_DIR
    expected_files = set(RECORD_FILES) | {"README.md"}
    present_files = {p.name for p in record.iterdir()} if record.is_dir() else set()
    if present_files != expected_files:
        fail(f"audits/{RECORD_DIR}/ file set mismatch: {sorted(present_files ^ expected_files)}")
    for fname, expected_sha in RECORD_FILES.items():
        got_sha = hashlib.sha256((record / fname).read_bytes()).hexdigest()
        if got_sha != expected_sha:
            fail(f"sha256 drift in audits/{RECORD_DIR}/{fname}: {got_sha} != {expected_sha}")
    replay_summary = (record / "r.summary.txt").read_text(encoding="utf-8")
    for line in ("REPLAY_OK", "POST_REPLAY missing=0 [] type_mismatch=0 []"):
        if not re.search(r"(?m)^" + re.escape(line), replay_summary):
            fail(f"audits/{RECORD_DIR}/r.summary.txt has no line starting with '{line}'")
    record_rows = 0
    for fname, expected_count in RECORD_AXIOM_OUTPUTS:
        txt = (record / fname).read_text(encoding="utf-8")
        if re.search(r"(?im)^.*\berror:", txt):
            fail(f"raw error line found in audits/{RECORD_DIR}/{fname}")
        rows = AXIOM_LINE.findall(txt)
        if len(rows) != expected_count or len({n for n, _ in rows}) != expected_count:
            fail(f"axiom count mismatch in audits/{RECORD_DIR}/{fname}: got {len(rows)}, expected {expected_count}")
        for name, ax_str in rows:
            ax_set = {x.strip() for x in ax_str.split(",") if x.strip()}
            if not ax_set <= ALLOWED_AXIOMS:
                fail(f"non-standard axiom in audits/{RECORD_DIR}/{fname} for {name}: {ax_set}")
        record_rows += expected_count
    print(
        f"PASS record audits/{RECORD_DIR}/: {len(RECORD_FILES)}/{len(RECORD_FILES)} SHA-256 pins, replay summary "
        f"lines present, {record_rows} rows of `#print axioms`, all <= {{propext, Classical.choice, Quot.sound}}"
    )
    # 8. The paper's PDF is part of the checkout
    pdf_path = PAPER / "unified_artin_proof.pdf"
    if not pdf_path.is_file() or pdf_path.read_bytes()[:5] != b"%PDF-":
        fail("paper/unified_artin_proof.pdf is missing or is not a PDF file")
    print("PASS paper/unified_artin_proof.pdf present (a PDF file; not compared with the LaTeX source)")
    print("ALL STANDALONE STATIC CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
