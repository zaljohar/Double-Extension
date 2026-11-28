# Dedicated categorical semantic audits (S1–S7)

The frozen interface is `DESTHU/Specification.lean`, the generated explicit formulas in `DESTHU/Instances.lean`, `Challenge.lean`, and the comparator and audit target manifests. `Challenge.lean` contains only statement fixtures and is never imported by `Solution.lean`. The solution contains no admitted declarations or custom axioms. The evidence ZIP records the results of these checks and the exact dependencies reported by Lean.

| Gate | Required evidence |
|---|---|
| S1 | Named-variable syntax with lexical binding; proof `firstOnly_independent`. No second membership in comprehension. |
| S2 | `realize`, `uniform_of_members`, HU membership and subset closure, powersets, pair uniqueness and coordinate recovery. |
| S3 | Actual first-language formula codes for each collection, regeneration reproducibility, internal graph construction and graph extensionality. |
| S4 | Category identity/composition with both unit laws and associativity, terminal objects, and commuting product and equalizer triangles on the same HU domain, plus Mathlib finite limits. |
| S5 | Exponential evaluation and universal currying; monomorphism characterization and two-element classifier with a unique classifying arrow and the pullback universal property. |
| S6 | Original relational B5 instances, derived von Neumann omega, successor injectivity, internal recursion and NNO for arbitrary arrows from the terminal object. No external Nat recursion in the object-theoretic proof. |
| S7 | Frozen endpoint `core_topos` and `extension_topos`; proper-class correction; all explicit theorem dependency reports limited to the three standard Lean axioms. |

The frozen audit target manifest lists the challenge declarations. The reporter also requires the axiom reports for the diagrammatic theorems in S4, S5 and S6. Missing reports or unpermitted axioms fail the verification. The hash check and source regeneration check require byte-for-byte preservation of the specification and generated fixtures.

## Review of the stated theory

- Both extensionalities quantify over the corresponding membership relation. Comprehension produces a second extension for a syntactic first-language formula. Quantifiers update the assignment at their bound index, and the comprehension argument occupies index zero. `firstOnly_independent` proves that changing second membership leaves evaluation of those formulas invariant.
- The guarded uniformity scheme uses uniform parameters at the free indices other than the comprehension argument, and the guard is absence of second self-membership. `FullExtension` separately assumes a uniform first-universal object, a uniform first-subset powerset for every uniform object, and uniformity for every object all of whose second members are uniform. The proof uses the last condition to transfer comprehension results to first membership when the collected elements are uniform.
- B5 quantifies over first-order formulas in the full two-membership language. The induction domain is the intersection predicate of all first-membership inductive objects, with zero and successor given relationally. The proof realizes that predicate as a hereditary object and proves recursion using two explicit B5 instances. It accommodates nonstandard models.
- The diagram results use the same objects and the same graph codes as the frozen specification. Composites are relational compositions, and graph equality follows from ordered-pair uniqueness and first extensionality. The proof distinguishes the internal class of HU objects from a first-membership set with exactly those members.

These conclusions apply to the definitions in this archive. A source-level correspondence with the original extended rank-frame definitions requires that source and a separate proof. The checks establish a conditional theorem about models satisfying the supplied axioms.
