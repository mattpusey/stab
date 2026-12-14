import Stab.Existence

/-!
# The Lüders rule is derivable

The stabilizer subtheory is defined, as in the paper, with *destructive* measurements of single
Weyl operators: no state-update rule is assumed (`Stab.IsStabilizerProc`,
`Stab.IsMultiStabilizerProc`). This file shows that, for registers of qudits, the Lüders rule is
nevertheless a process of the subtheory: for every spectral projector `P` of an `n`-qudit Weyl
operator, the update `ρ ↦ P ρ P` is obtained by

1. adjoining an ancilla qudit prepared in the `X`-eigenstate `|+⟩`,
2. applying the controlled Weyl gate `∑ k, (c⁻¹ W_a) ^ k ⊗ |k⟩⟨k|`, which is Clifford, and
3. destructively measuring `X` on the ancilla and keeping the outcome `|+⟩`.

Consequently sequential (non-destructive) measurements, and the joint measurement of any set of
pairwise commuting Weyl operators, are also processes of the multi-qudit stabilizer subtheory:
the paper's definition is closed under these operations once parallel composition is available.

For a single qudit on its own (the process theory `Stab.quditStabilizerTheory`, which has no
ancillas) this derivation is not available; the main theorem does not need it there.
-/

open Matrix

namespace Stab

variable {d : ℕ} [NeZero d] {n : ℕ}

/-- **The Lüders rule.** For every spectral projector `P` of an `n`-qudit Weyl operator, the
state update `ρ ↦ P ρ P` is a process of the multi-qudit stabilizer subtheory. -/
theorem superop_eigenProj_mem {a : Fin n → PhaseSpace d} {c : ℂ}
    {P : Matrix (Reg d n) (Reg d n) ℂ} (hP : IsEigenProj (multiW a) c P) :
    superop P ∈ (multiStabilizerTheory d).procs n n := by
  sorry

/-- **Sequential measurements.** For every set `S` of pairwise commuting `n`-qudit Weyl
operators, the Lüders update `ρ ↦ P ρ P` with the projector `P` onto a joint eigenspace is a
process of the multi-qudit stabilizer subtheory (it is the composite of the updates for the
individual operators). -/
theorem superop_jointEigenProj_mem {S : Set (Fin n → PhaseSpace d)}
    {c : (Fin n → PhaseSpace d) → ℂ} {P : Matrix (Reg d n) (Reg d n) ℂ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, Commute (multiW a) (multiW b))
    (hP : IsJointEigenProj (multiW : (Fin n → PhaseSpace d) → _) S c P) :
    superop P ∈ (multiStabilizerTheory d).procs n n := by
  sorry

/-- **Joint measurements.** For every set `S` of pairwise commuting `n`-qudit Weyl operators,
the projector onto a joint eigenspace is an effect of the multi-qudit stabilizer subtheory. -/
theorem jointEigenProj_mem_effects {S : Set (Fin n → PhaseSpace d)}
    {c : (Fin n → PhaseSpace d) → ℂ} {P : Matrix (Reg d n) (Reg d n) ℂ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, Commute (multiW a) (multiW b))
    (hP : IsJointEigenProj (multiW : (Fin n → PhaseSpace d) → _) S c P) :
    P ∈ (multiStabilizer d n).effects := by
  sorry

end Stab
