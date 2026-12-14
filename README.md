# stab

A Lean 4 / Mathlib formalisation of

> D. Schmid, H. Du, J. H. Selby, M. F. Pusey,
> *Uniqueness of noncontextual models for stabilizer subtheories*,
> Phys. Rev. Lett. **129**, 120403 (2022), [arXiv:2101.06263](https://arxiv.org/abs/2101.06263).

**Status: definitions and statements only.** All definitions are complete; almost every theorem
is stated with `sorry` in place of its proof.

## Building

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

Lean `v4.36.0`, Mathlib `v4.36.0` (see `lean-toolchain`, `lakefile.toml`).

## Layout

| File | Paper | Contents |
| --- | --- | --- |
| `Stab/Weyl.lean` | App. A | `ω`, `X`, `Z`, Weyl operators `W (p, q) = Z ^ p X ^ q`, Hadamard gate; Eqs. (A1)–(A3), (A6), (A8), (C10), (C14), (C18) |
| `Stab/Stabilizer.lean` | App. A | Clifford unitaries, stabilizer states / measurements / transformations, `stabilizerSubtheory`, `quditStabilizer d`; Eqs. (A4), (A5), (A7) |
| `Stab/FrameRep.lean` | main text, App. B | `FrameRep` (minimal frame representation), `ξ_ρ`, `ξ_E`, `ξ_ℰ`, `IsNonneg`; Eqs. (2)–(6); Lemmas 1, 2, 3 |
| `Stab/Gross.lean` | main text | Gross's phase point operators `phasePoint`; Eqs. (7), (8) |
| `Stab/MainTheorem.lean` | Thm 1, App. C | single-particle main theorem and the steps of its proof, Eqs. (C6)–(C22) |
| `Stab/MultiParticle.lean` | Thm 1, App. C.4 | tensor products, `multiStabilizer d n`, multi-particle main theorem |
| `Stab/Computation.lean` | Thm 2 | negativity in Gross's representation implies contextuality |

Main statements:

* Theorem 1(a): `Stab.gross_isNonneg`, `Stab.eq_gross_of_isNonneg`
  (multi-particle: `Stab.multi_gross_isNonneg`, `Stab.multi_eq_gross_of_isNonneg`)
* Theorem 1(b): `Stab.not_isNonneg_of_even` (multi-particle: `Stab.multi_not_isNonneg_of_even`)
* Theorem 2: `Stab.not_isNonneg_adjoinState_of_gross_neg`,
  `Stab.multi_not_isNonneg_adjoinState_of_gross_neg`
* Lemma 1: `Stab.FrameRep.ext_F`, `Stab.FrameRep.exists_of_basis`, `Stab.FrameRep.existsUnique_dual`
* Lemma 2: `Stab.FrameRep.transRep_superop_eq_perm`
* Lemma 3: `Stab.FrameRep.effectRep_eigenProj_eq_zero_or_one`, `Stab.FrameRep.existsUnique_outcome`,
  `Stab.FrameRep.stateRep_eigenProj_pos_iff`

## Modelling choices

These are the places where the formalisation had to make the paper's prose precise. They are
the things to check first.

1. **Representations are frame representations.** The paper imports the structure theorem of
   arXiv:2005.07161 (Cor. VI.2, Prop. VI.6): a diagram-preserving quasiprobability
   representation of a full-dimensional subtheory is a minimal frame representation, and the
   frame of a composite system is the tensor product frame. The formalisation starts from
   there, as Appendix C does: a "nonnegative, diagram-preserving quasiprobability
   representation of `T`" is a `FrameRep R` with `R.IsNonneg T`. The structure theorem itself
   is not formalised.
2. **Measurements are instruments.** The stabilizer subtheory contains, as a transformation,
   the Lüders update `ρ ↦ P ρ P` for every spectral projector `P` of a Weyl operator. Effects
   are "transformation, then discard". This gives the joint measurements of commuting Weyl
   operators used for Eq. (C19).
3. **Uniqueness is up to relabelling** of the sample space: `∃ e : Λ ≃ ℤ_d × ℤ_d, ∀ λ, F λ = A (e λ)`.
4. **The outcomes `v_{p,q}` are handled multiplicatively**, as `f (p, q) = ω ^ v_{p,q} = tr (F_{0,0} W_{p,q})`
   (`Stab.IsWeylValueAssignment`), which avoids the "mod `d`, possibly half-integer" bookkeeping
   in even dimension.
5. **Multi-particle.** Each qudit `i` gets its own frame representation `R i` and the composite
   system the product frame; the multi-particle theorems are reduced to the single-particle
   ones by `Stab.isNonneg_of_pi_isNonneg`.
6. **Theorems 2 and 3.** "Promotes the stabilizer subtheory to universal quantum computation"
   is not formalised. Theorem 2 is stated in the form "negative in Gross's representation ⟹ no
   nonnegative representation of the stabilizer subtheory together with `ρ`"; Theorem 3 is
   omitted.

## A sign in the paper

The main text defines `W^G_{p,q} := ω^{2⁻¹pq} W_{p,q}`. With that sign the operators of Eq. (7)
are not Hermitian; the relation consistent with Appendix C (Eq. (C22) and the line after it) is
`W^G_{p,q} = ω^{-2⁻¹pq} W_{p,q}`, which is what `Stab.grossW` uses.
`scripts/check_conventions.py` checks this, and the other identities stated in `Weyl.lean` and
`Gross.lean`, numerically for small `d`.
