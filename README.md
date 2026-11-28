# DEST: hereditarily uniform realm, elementary topos and natural-number object

See the accompanying verification evidence ZIP for the executed kernel checks, checker logs, source and export hashes, and isolation mode.

This standalone Lean 4 repository targets the mathematical consequence of DEST + U(V) + UP + UC2. In fact the proof uses only the sufficient `Core` fragment of both extensionalities, first-language comprehension, original relational induction B5, and UC2. It does not assume Foundation, Replacement, external standardness, unrestricted semantic comprehension, or that arbitrary external functions have internal representatives.

The frozen endpoints express the universal properties of internal graphs. `DESTHU/Diagrams.lean` constructs a Mathlib category on those same graphs and gives the universal properties as equalities of composites. See `PROOF.md` for the derivation and its scope. The theorems are conditional on a model satisfying the stated axioms.

## Files

- `DESTHU/Specification.lean`: frozen first-order syntax, semantic axioms and independent categorical endpoint.
- `DESTHU/Instances.lean`: generated explicit formula instances, including the two induction formulas; generated reproducibly by `scripts/generate.py`.
- `DESTHU/Closure.lean`: hereditary closure, powersets, pairs, products and the proper-class theorem.
- `DESTHU/Graphs.lean`: internal graph construction, identity/composition, terminal, products, equalizers.
- `DESTHU/Topos.lean`: exponentials, monic iff injective, classifier and factorization.
- `DESTHU/NNO.lean`: derived omega and internal recursion.
- `DESTHU/Diagrams.lean`: category laws, finite-limit and exponential diagrams, classifier pullbacks, and the diagrammatic natural-number object.
- `DESTHU/FiniteLimits.lean`: Mathlib finite limits from the verified terminal object, binary products and equalizers.
- `DESTHU/LanguageAudit.lean`: semantic independence of second membership for first-language formulas.
- `Solution.lean`: combined endpoints; `Challenge.lean`: separate statement fixtures, not proof code.
- `VerificationAudit.lean`, `scripts/` and `.github/workflows/verify.yml`: pinned verification infrastructure.

## Verification

Use Lean and Mathlib v4.36.0 with the committed manifest.

```bash
lake exe cache get Mathlib.Tactic Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
bash scripts/five-lock.sh
```

The frozen files are listed in `specification.sha256`. The Challenge module supplies the statement fixtures for Comparator. It is separate from Solution. Comparator matches the frozen endpoints and all bundled checkers receive the same focused Solution export, including the diagrammatic theorems. The seven audit rows record the required Lean axiom reports. See `SEMANTIC_AUDIT.md` for the accompanying mathematical review and its scope.

The verification script defaults to Comparator's built-in sandbox. The evidence records the isolation mode used for the particular run.
