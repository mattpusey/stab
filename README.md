# stab

A Lean 4 / Mathlib formalisation of

> D. Schmid, H. Du, J. H. Selby, M. F. Pusey,
> *Uniqueness of noncontextual models for stabilizer subtheories*,
> Phys. Rev. Lett. **129**, 120403 (2022), [arXiv:2101.06263](https://arxiv.org/abs/2101.06263).

together with the representation (structure) theorem it relies on, from

> D. Schmid, J. H. Selby, M. F. Pusey, R. W. Spekkens,
> *A structure theorem for generalized-noncontextual ontological models*,
> [arXiv:2005.07161](https://arxiv.org/abs/2005.07161).

**Status: complete** (branch `claude/original-statement-luders`). This branch reads the paper's
definition of the stabilizer subtheory literally (destructive measurements of single Weyl
operators), with no update rule and no joint measurements, and replaces the steps that seemed to
need them by state-based arguments; see "Modelling choices". (The branch
`claude/pensive-meitner-16rdki` has the same results with joint measurements of commuting sets
as generators.) Every statement is proved. There is no `sorry`, and no declaration depends on any
axiom beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`); run
`lake env lean scripts/AxiomAudit.lean` to check. This covers:

* Theorem 1(a) (existence and uniqueness) and Theorem 1(b), single- and multi-particle, both for
  frame representations and for abstract diagram-preserving quasiprobability representations;
* the representation (structure) theorem of arXiv:2005.07161, its dimension corollary, its
  converse, and its extension to parallel composition;
* Lemmas 1–3 and Theorem 2 (in the form described below);
* that Gross's representation is nonnegative on the whole stabilizer subtheory (Gross's 2006
  result, which the paper cites).

What is *not* formalised is listed under "Modelling choices": the notion of promoting the
stabilizer subtheory to universal quantum computation (so Theorem 3, and the computational
premise of Theorem 2), and the equivalence between nonnegative quasiprobability representations
of the GPT and noncontextual ontological models of the operational theory.

## Building

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

Lean `v4.36.0`, Mathlib `v4.36.0` (see `lean-toolchain`, `lakefile.toml`).

## Layout

| File | Source | Contents |
| --- | --- | --- |
| `Stab/Weyl.lean` | App. A | `ω`, `X`, `Z`, Weyl operators `W (p, q) = Z ^ p X ^ q`, Hadamard gate; Eqs. (A1)–(A3), (A6), (A8), (C10), (C14), (C18) |
| `Stab/ProcessTheory.lean` | arXiv:2005.07161 | subtheories of quantum theory as process theories: `ProcessTheory`, `IsGPT`, `IsFullDimensional`; states and effects as processes from / to the trivial system |
| `Stab/Stabilizer.lean` | App. A | Clifford unitaries, pure stabilizer states, spectral projectors, the stabilizer process theory `quditStabilizerTheory d` and its states / effects / transformations `quditStabilizer d`; Eqs. (A4), (A5), (A7) |
| `Stab/FrameRep.lean` | main text, App. B | `FrameRep` (minimal frame representation), `ξ_ρ`, `ξ_E`, `ξ_ℰ`, `IsNonneg`; Eqs. (2)–(6); Lemmas 1, 2 |
| `Stab/OutcomeDeterminism.lean` | App. B | Lemma 3 |
| `Stab/QuasiModel.lean` | arXiv:2005.07161 | `QuasiModel` (diagram-preserving quasiprobability representation), the **structure theorem**, its dimension corollary and its converse |
| `Stab/Gross.lean` | main text | Gross's phase point operators `phasePoint`; Eqs. (7), (8) |
| `Stab/ValueAssignment.lean` | App. C | the constraints (C13), (C15), (C19) on the Weyl outcomes and the case analysis on `d`, Eqs. (C16)–(C22) |
| `Stab/MainTheorem.lean` | Thm 1, App. C | single-particle main theorem (for frame representations and for quasiprobability representations) and the steps of its proof, Eqs. (C6)–(C15) |
| `Stab/Tensor.lean` | | tensor products of operators and frames, registers of qudits, parallel composition of processes |
| `Stab/MultiParticle.lean` | Thm 1, App. C.4 | `multiStabilizerTheory d`, `RegisterModel`, the structure theorem with parallel composition, multi-particle main theorem |
| `Stab/Existence.lean` | Thm 1(a) | Gross's representation is nonnegative on the stabilizer subtheory |
| `Stab/Computation.lean` | Thm 2 | negativity in Gross's representation implies contextuality |

Main statements:

* Theorem 1(a), uniqueness: `Stab.QuasiModel.eq_gross_of_isNonneg`
  (multi-particle: `Stab.RegisterModel.eq_gross_of_isNonneg`)
* Theorem 1(a), existence: `Stab.QuasiModel.exists_gross`
  (multi-particle: `Stab.RegisterModel.exists_gross`)
* Theorem 1(b): `Stab.QuasiModel.not_isNonneg_of_even`
  (multi-particle: `Stab.RegisterModel.not_isNonneg_of_even`)
* The representation (structure) theorem of arXiv:2005.07161:
  `Stab.QuasiModel.existsUnique_frameRep`, with parallel composition
  `Stab.RegisterModel.existsUnique_frameRep`; dimension corollary `Stab.QuasiModel.card_eq`;
  converse `Stab.QuasiModel.exists_of_frameRep`
* Theorem 1 for frame representations (what Appendix C proves): `Stab.eq_gross_of_isNonneg`,
  `Stab.not_isNonneg_of_even`, `Stab.gross_isNonneg`, and `Stab.multi_*`
* Theorem 2: `Stab.not_isNonneg_adjoinState_of_gross_neg`,
  `Stab.multi_not_isNonneg_adjoinState_of_gross_neg`
* Lemma 1: `Stab.FrameRep.ext_F`, `Stab.FrameRep.exists_of_basis`, `Stab.FrameRep.existsUnique_dual`
* Lemma 2: `Stab.FrameRep.transRep_superop_eq_perm`
* Lemma 3: `Stab.FrameRep.effectRep_eigenProj_eq_zero_or_one`, `Stab.FrameRep.existsUnique_outcome`,
  `Stab.FrameRep.stateRep_eigenProj_pos_iff`

## Modelling choices

These are the places where the formalisation had to make the prose of the two papers precise.
They are the things to check first.

1. **The stabilizer subtheory is a process theory.** Systems are the trivial system and the
   qudit (single-particle), or registers of `n` qudits for all `n` (multi-particle). A process
   is a linear map on operators; states and effects are the processes from and to the trivial
   system. The subtheory is generated by pure stabilizer state preparations, Clifford
   superoperators, measurement effects and discarding, under sequential composition and
   mixtures (and parallel composition, in the multi-particle case).
2. **Measurements are exactly as in the paper** (this branch): destructive measurements of
   single Weyl operators. The spectral projectors of each Weyl operator are effects; no joint
   measurement of commuting sets and no state-update rule is assumed. (The branch
   `claude/pensive-meitner-16rdki` instead takes joint measurements of commuting sets of Weyl
   operators as generators.) Where the paper's arguments appear to need more than this, the
   formal proofs use *state-based* arguments instead:
   * Lemma 3 for degenerate measurements, and full-dimensionality: every spectral projector of
     a Weyl operator is a sum of pure stabilizer states
     (`Stab.IsEigenProj.eq_sum_isPureStabilizerState`);
   * the step before Eq. (C19): two commuting Weyl operators have a joint eigenbasis of pure
     stabilizer states (`Stab.exists_joint_eigenbasis`). Every ontic state is in the support of
     one of them, and on that support the outcomes of the two operators and of their product
     (itself a Weyl operator, up to a phase) are fixed, so they multiply. No joint measurement
     is needed.

   This relies on item i) of the paper's definition being read as including the joint
   eigenstates of *sets* of Weyl operators as preparable states.
3. **A diagram-preserving quasiprobability representation** (`QuasiModel`) is a map `ξ` from
   processes `s → t` to real `Λ t × Λ s` matrices with: `ξ id = 1`, `ξ (g ∘ f) = ξ g * ξ f`,
   one-point sample space for the trivial system, discarding ↦ all-ones row, closed diagrams ↦
   their probability, mixtures and coarse-grainings preserved. It is nonnegative if all these
   matrices have nonnegative entries. `ξ` is a function of the linear map, so it is
   context-independent by construction (it is a representation of the GPT, not of the
   unquotiented operational theory); the equivalence with noncontextual ontological models of
   the operational theory (arXiv:2005.07161, "Three equivalent notions of classicality") is not
   formalised.
4. **Parallel composition is preserved strictly** (`RegisterModel`): the sample space of `n`
   qudits is `Λ ^ n` and `ξ (f ⊗ g) = ξ f ⊗ ξ g`.
5. **The structure theorem is stated for subtheories of quantum theory**, not for abstract
   GPTs: under `IsGPT` (closure under composition and mixtures, zero processes, discarding,
   Hermiticity preservation) and `IsFullDimensional` (states and effects span the Hermitian
   operators), every `QuasiModel` is a frame representation `ξ f (λ'|λ) = tr (D_λ' f(F_λ))`
   for a unique family of minimal frames; for register theories the frames are tensor products
   of a single-qudit frame.
6. **Uniqueness is up to relabelling** of the sample space: `∃ e : Λ ≃ ℤ_d × ℤ_d, ∀ λ, F λ = A (e λ)`.
7. **The outcomes `v_{p,q}` are handled multiplicatively**, as `f (p, q) = ω ^ v_{p,q} = tr (F_{0,0} W_{p,q})`
   (`Stab.IsWeylValueAssignment`), which avoids the "mod `d`, possibly half-integer" bookkeeping
   in even dimension.
8. **Theorems 2 and 3.** "Promotes the stabilizer subtheory to universal quantum computation"
   is not formalised. Theorem 2 is stated, at the level of frame representations, in the form
   "negative in Gross's representation ⟹ no nonnegative representation of the stabilizer
   subtheory together with `ρ`"; Theorem 3 is omitted.

## A sign in the paper

The main text defines `W^G_{p,q} := ω^{2⁻¹pq} W_{p,q}`. With that sign the operators of Eq. (7)
are not Hermitian; the relation consistent with Appendix C (Eq. (C22) and the line after it) is
`W^G_{p,q} = ω^{-2⁻¹pq} W_{p,q}`, which is what `Stab.grossW` uses.
`scripts/check_conventions.py` checks this, and the other identities stated in `Weyl.lean` and
`Gross.lean`, numerically for small `d`.
