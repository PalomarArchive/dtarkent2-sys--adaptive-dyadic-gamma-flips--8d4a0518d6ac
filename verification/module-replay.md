# Module-system replay of the 19 SQ6 statements

**Accepted** by all six kernels on 2026-12-20 UTC (December 19 in New York).
This local WSL run used Lean 4.35.0 and the inputs listed below. Before
the run, each input in the build workspace matched the corresponding file
in [commit ae41a17](https://github.com/dtarkent2-sys/adaptive-dyadic-gamma-flips/tree/ae41a17c7a6244d2d086987bf5a1f00784f020b7).
The same hashes were checked after the run. The manuscript appendix
documents an earlier run on the pre-port workspace.

## Commands and results

See the [rebuild instructions](../README.md#rebuild) for the kernel binaries.
All three commands exited successfully. The build warned about the 19
statement placeholders in `Challenge.lean` and emitted linter warnings.
The solution in `Main.lean` imports the proof modules separately.

```sh
lake build
lake env lean tools/check_axioms.lean
lake comparator --paranoid
```

## Comparator output

The following excerpt starts after export from `Main`. Comparator ran
nanoda twice, so seven acceptance lines represent six distinct kernels.

```text
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 48841 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: accepted 48844 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: accepted 48844 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

## Axiom audit

```text
'SQ6.encloseN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.tail_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.tailtest_79' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.tailtest_64_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.vrun_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.partial_ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.material' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.gex_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.gex_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.cluster' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.centered' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.dyadic_cert_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.robust_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.variance_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.v3book_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.v3book_reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.global_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'SQ6.remark42_unused_allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## SHA-256 inputs

The manifest covers all 39 Lean files, the Lean toolchain pin, the Lake
configuration and dependency manifest, and the Comparator configuration.

```text
287bc9178d0179619932c7f67395ef12beb9c110625f8d0ae3441b810e2b8a39  Challenge.lean
4f7e5a742bcfe156e5cee794befa6588ac663ac23399d43d446e2df8c8f65492  Main.lean
7f345156b91bcb13b93b2331280b1fec48693926648cdec3c6d1f75a83a6e573  Lemmas/Centered.lean
e1fbf0cab31cfbbe84cff6060a8951afad50e74c2cecb1123909cdf994702b78  Lemmas/Cluster.lean
326f4168dae13d39c089f2ac7dd1bfa01663fabe25b17a06173a33aa0561169f  Lemmas/Defs.lean
4070bea7e7de6f6d2d5f6279d99b66309ee21c4176bf5c97430bebcdee181ea4  Lemmas/DyadicAssemble.lean
bbf7c6f85ca7d9e06579bc4ab5933626ddeb9d6ac236250ddc22359595b3de82  Lemmas/DyadicBuild.lean
6fa4268ca0e659e3ed12df86952d69897a152d3d5d7011b9f7816e8d67b018d1  Lemmas/DyadicCert.lean
9d931ed8f9879dfb7e495c1b25191b9fda2f50c3ecf98e936efeddea707ad916  Lemmas/DyadicErr.lean
043e725e13f3537850f1692bbd93c8e174039f7e87eff14e736e1f20730a18d2  Lemmas/DyadicErrA.lean
e5ad4898100479938112456b25c68834490028d973285b58139fa4981cf200cc  Lemmas/DyadicErrB.lean
6a247616aa2c6c9cb446b01176a29d64d40e3a8ba03be49f9f45c7394ad0e3b0  Lemmas/DyadicErrC.lean
8ee70c87a8b403212038d78a83ae9372e13f1823a721df5406c4457f37295667  Lemmas/DyadicGap.lean
db7269348b64799c6365296b4926b635bd199dfa2f80749a2a192aa807bcdc54  Lemmas/DyadicGrid.lean
b3fb10685e15a2deff247d99b951437211494b3fb1f9dd2ed7718c31a22dd3d3  Lemmas/DyadicMargin.lean
8dbad6d2bfc71db395a681cfc01a9efbb88619ce34edaac82de6b575c7745397  Lemmas/DyadicRoots.lean
5f7387e66797d449f5e03efe0c9c2a36b7eae2954c54d91a1319dab9f98c0a4f  Lemmas/DyadicSign.lean
b5b850138683a1fa5985a4a553ed92a87e915fdd95c9d9f5142b1392f090a317  Lemmas/DyadicVtest.lean
f1151ef53a39bd6171dfe1440db30c458d0f087521b646f8a2486aa1af1d85c1  Lemmas/EncloseN.lean
5d2dfa71e135862e1818d6b3f49d118b9623349983afeb059274c55ef92d01b5  Lemmas/GexBridge.lean
0191e151e2e861dda3ef8c4ce9fbb963f8fe0608308d4ecc538adce46bf8fa87  Lemmas/GexZero.lean
0833457fa7204980013c4405e32823a39b55194b23b190e4f6b55c313b011a12  Lemmas/GlobalComplete.lean
43ce052590ef7b1449902bf08d2b7d582661a178c94c0baee1df08565fe26c70  Lemmas/Material.lean
f7b631033a5afc799e43a9a1e78e35c27d339338d3a19ef3400a3e725c2a5f9b  Lemmas/PartialLedger.lean
b71355631b69a99982a20810a2b6ad2ba48b239e1ca0ee9bf645fd159d80aa2c  Lemmas/Remark42.lean
d4fe9dfabf6580421fd1cc2475590b180a8f767fb331c3064295bff8a088a7b9  Lemmas/RobustTerm.lean
7deed13a69682f9ee934e6570e770a69d7f5980688474b01547649293d992056  Lemmas/Shrink.lean
e01db6b93b142108ecfd1552119889dd29e280f0fdc2b973f2136868feb11854  Lemmas/TailPositive.lean
63bc075cac6694dd61382224454f709a17b3355d8d67997c31737bf0e78b887a  Lemmas/TailTest64.lean
2664c9775d56a74cbac06232d81a595b52b31582522fed398d8525963d3c6388  Lemmas/TailTest79.lean
ff55d4b15cf651be7eba06d622758e1bfb232f81b1ed709ba10f3267a1542dc6  Lemmas/V3A.lean
ae0680198d6b2ef0f7ed0e22d346070727b587b2860706f32922047d2c53fb85  Lemmas/V3B.lean
17952337dcd26f4b6516bd1fcf887383653c34da813544b350ff77d426203645  Lemmas/V3BookEq.lean
d2639927475b9b873405fa76dcde9b4b193202230da74d41018c00a7dbe01c39  Lemmas/V3BookReduced.lean
437fd3d8b2b3771720503ad9e9aaa28687739f915cec7c4969eae6b1863a7bf0  Lemmas/V3Bound.lean
49d3c9b999c56bff9c3dfd6989c4a353a941d87523cca3240dae9b22c8db0ad7  Lemmas/V3C.lean
3f92bbeb9e122da09433127e03802c0dd52621fcc29e67081adeb6f8cbe1d9d9  Lemmas/VarianceMax.lean
f7d892156ef5e5214bc37c4fcbbcfc96d548e114868457cfcc50d5732c28657a  Lemmas/VrunSound.lean
50cc78aa3e67e421446e63bbd6c00e22df4e8944a9011b611909e40068eb5b1e  tools/check_axioms.lean
b7e68e1d2e1423e52e8e9447a9af932a0175c082f60874ebe737f60ef7d349d0  lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
1aa9f148be18d02972786a0ed00406d28abdbbc2525368d8d085f98845391f8f  lake-manifest.json
261fa0f28a469d872bba129bbaec43de51507746cde1c2105a32c5e669f73c8f  comparator.json
```
