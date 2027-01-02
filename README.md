# HOD-supercompactness and homogeneous forcing, in Lean

[![Lean Action CI](https://github.com/formal-set-theory/lean4-hod-supercompactness/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-set-theory/lean4-hod-supercompactness/actions/workflows/lean_action_ci.yml)

An unfinished Lean 4 formalization of H. Jakob, E. Kaplan and A. Poveda, *HOD-supercompactness and the optimality of Woodin's HOD dichotomy*, [arXiv:2611.37205v1](https://arxiv.org/abs/2611.37205v1) (27 November 2026), a preprint.

**The main theorem of the paper is not formalized.** Proved so far are the lemmas on homogeneous forcing and HOD of Section 2 and the lemma of Section 4 on disjoint clubs for nowhere stationary sets. This repository makes no claim about the results that the table below lists as not formalized.

The library builds with no `sorry` and no axiom beyond Lean's standard [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); [`scripts/Audit.lean`](scripts/Audit.lean) checks this for every declaration. AI agents wrote the definitions and the proofs, and no person has reviewed them.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2: self-inverse automorphisms modulo equivalence, homogeneity, `HOD^{V[G]} ⊆ HOD^V` | proved |
| Section 2: HOD-supercompact cardinals, the HOD hypothesis, weak extender models, the generic HOD | defined |
| Section 2: the canonical well-order of HOD | defined, with its absoluteness on levels `V_l` |
| Section 2: iterations with nonstationary support (cited facts) | proved for inaccessible active stages, in [lean4-prikry-forcing](https://github.com/formal-set-theory/lean4-prikry-forcing) |
| Section 3: the coherent sequence and the Radin-like forcing | not formalized |
| Section 4: disjoint clubs for nowhere stationary sets | proved |
| Section 4: coherent representations, homogeneity of the iteration | not formalized |
| Section 5: the main theorem | not formalized |
| Section 6: successors of singular cardinals | not formalized |

## Proved results

`V` is an arbitrary model of ZFC, which need not be well-founded. The theorems marked ★ are in the Challenge, [`palomar/HODSupercompactness/Challenge.lean`](palomar/HODSupercompactness/Challenge.lean), which states them with every definition written out.

| Label in the paper | Lean | Statement |
| --- | --- | --- |
| `Lemma: Self-Inverse Auto mod Equiv is DEmb` | [`SetModel.IsSelfInv.isDenseEmb`](HODSupercompactness/Homogeneity.lean#L114) | an order-preserving `Γ : P → P` with `p ≤ Γ(Γ(p)) ≤ p` is a dense embedding |
| `Lemma: Self-Inverse Auto mod Equiv gives Generic` | [`SetModel.IsSelfInv.preimage_eq`](HODSupercompactness/Homogeneity.lean#L124), [`SetModel.IsSelfInv.isGen`](HODSupercompactness/Homogeneity.lean#L135) | the preimage of a generic filter under `Γ` is the upward closure of its image, and is generic |
| `Lemma: Almost Homogeneity` | [`SetModel.IsHomog.forces_iff`](HODSupercompactness/Homogeneity.lean#L356) | if a poset is homogeneous modulo equivalence, and one condition forces a formula about elements of `V`, then every condition forces it |
| the same, for generic extensions | [`HODSupercompactnessChallenge.almostHomogeneity`](palomar/HODSupercompactness/Challenge.lean#L498) ★ | any two generic extensions by such a poset satisfy the same formulas about elements of `V` |
| `lemma:HODincluded` | [`HODSupercompactnessChallenge.hod_included`](palomar/HODSupercompactness/Challenge.lean#L509) ★ | if the poset is also ordinal definable, then `HOD^{V[G]} ⊆ HOD^V` |
| `Lemma: C-Sequence for NWS` | [`HODSupercompactnessChallenge.exists_clubs`](palomar/HODSupercompactness/Challenge.lean#L520) ★ | a nowhere stationary set `A` of regular cardinals has pairwise disjoint clubs `C_α ⊆ α`, for `α ∈ A`, whose union is stationary in a regular cardinal `μ` only if `C_α ∩ μ` is a club in `μ` for some `α` |

The Challenge also states that generic extensions exist over countable models and are unique (★ [`HODSupercompactnessChallenge.exists_genExt`](palomar/HODSupercompactness/Challenge.lean#L484), [`HODSupercompactnessChallenge.genExt_unique`](palomar/HODSupercompactness/Challenge.lean#L490)), which ties its definition of `V[G]` to the usual one.

## Relation to the paper's proofs

| Result | Difference |
| --- | --- |
| `Lemma: Almost Homogeneity` | the paper transfers the forcing relation along the dense embedding `Γ`; here `Γ` maps a generic filter to another with the same generic extension, over a countable elementary submodel |
| `lemma:HODincluded` | the paper refers to classical arguments; the proof is written out, by induction on the rank |
| `Lemma: C-Sequence for NWS` | the paper's induction on `δ`, run over all ordinals `δ`, since the limit step applies the statement to ordinals that need not be regular; the clubs are chosen so that their regular elements are limit points, and in the limit step they start above the successors of the points of the dividing club |

[`docs/HODSupercompactness/paper_routes.tsv`](docs/HODSupercompactness/paper_routes.tsv) lists the results that each proof of the paper cites. [`scripts/route_check.py`](scripts/route_check.py) compares them with the formal proofs, and [`docs/HODSupercompactness/route_differences.tsv`](docs/HODSupercompactness/route_differences.tsv) records the differences.

## Building

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, the module system. Build with `lake build`, and audit the axioms with `lake env lean scripts/Audit.lean`.

| Directory | Contents |
| --- | --- |
| [`HODSupercompactness/`](HODSupercompactness) | the library |
| [`palomar/HODSupercompactness/`](palomar/HODSupercompactness) | the statements of the main proved results with all definitions, their proofs, and the metadata for the [Palomar](https://palomar-registry.org) registry |
| [`docs/HODSupercompactness/`](docs/HODSupercompactness) | the results that each proof of the paper cites |
| [`scripts/`](scripts) | the audit, the route check, the generator of the Challenge, and the tools for this document |

Set theory and forcing inside models of ZFC come from [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model), and iterations of Prikry-type forcings and ultrapowers from [lean4-prikry-forcing](https://github.com/formal-set-theory/lean4-prikry-forcing).

## Credits

- The mathematics is due to H. Jakob, E. Kaplan and A. Poveda, and to the works that they cite. They have not been contacted about this formalization.
- Maintained by The-Anh Vu-Le.
- Written by Claude (Opus 5.6, model `claude-opus-5-6`) in Claude Code, with the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill. No person has reviewed the statements or the proofs; Lean has checked the proofs.

## Licence

Apache 2.0 ([`LICENSE`](LICENSE)).
