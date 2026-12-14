import Stab.FrameRep

/-!
# Diagram-preserving quasiprobability representations and the structure theorem

This file formalises, for subtheories of quantum theory, the notion of a *diagram-preserving
quasiprobabilistic model* of a GPT (the definition "Quasiprobabilistic models of GPTs" of
Schmid, Selby, Pusey and Spekkens, arXiv:2005.07161) and states the *structure theorem* (the
theorem of the section "Structure theorem" there, with its corollary on the dimension and the
proposition "Diagram-preserving quasiprobabilistic models are exact frame representations"):
every such model of a full-dimensional theory is an exact (minimal) frame representation. The
paper being formalised cites these as Corollary VI.2 of arXiv:2005.07161.

A quasiprobabilistic model `ξ` of a process theory `T` assigns to every system `s` a finite
sample space `Λ s`, and to every process `f : s → t` a real matrix `ξ f` (a "quasisubstochastic
map" from `Λ s` to `Λ t`), such that:

* **diagram preservation** (sequential): `ξ id = 1` and `ξ (g ∘ f) = ξ g * ξ f`; the trivial
  system is represented by the one-point sample space;
* **deterministic effect preservation**: discarding is represented by marginalisation;
* **empirical adequacy**: closed diagrams (processes `I → I`) are represented by their
  probability;
* **convex-linearity**: mixtures and coarse-grainings are preserved.

States `ρ` are the processes `prep ρ : I → s`, so `ξ (prep ρ)` is a column vector, a
quasiprobability distribution on `Λ s`; effects `E` are the processes `meas E : s → I`, so
`ξ (meas E)` is a row vector, a response function. Diagram preservation with respect to
*parallel* composition is treated in `Stab.MultiParticle`.

The model is *nonnegative* if all these matrices have nonnegative entries. By the results of
the section "Three equivalent notions of classicality" of arXiv:2005.07161 (not formalised), nonnegative quasiprobabilistic models of the
GPT are the same thing as ontological models of the GPT, and correspond one-to-one to
generalised-noncontextual ontological models of the operational theory.
-/

open Matrix

namespace Stab

variable {ι : Type*} {H : ι → Type*} [∀ s, Fintype (H s)] [∀ s, DecidableEq (H s)]

/-- A *diagram-preserving quasiprobabilistic model* of the process theory `T`, with sample space
`Λ s` for the system `s` (the definition "Quasiprobabilistic models of GPTs" of
arXiv:2005.07161).

`ξ` is a function on all linear maps, but only its values on the processes of `T` are
constrained (or meaningful). -/
structure QuasiModel (T : ProcessTheory H) (Λ : ι → Type*) [∀ s, Fintype (Λ s)]
    [∀ s, DecidableEq (Λ s)] where
  /-- The quasistochastic matrix `ξ f (λ' | λ)` representing a process `f : s → t`. -/
  ξ : ∀ {s t : ι}, Proc H s t → Matrix (Λ t) (Λ s) ℝ
  /-- Diagram preservation: the trivial system has a one-point sample space. -/
  unique_I : Nonempty (Unique (Λ T.I))
  /-- Diagram preservation: identities. -/
  map_id : ∀ s, ξ (LinearMap.id : Proc H s s) = 1
  /-- Diagram preservation: sequential composition. -/
  map_comp : ∀ {s t u} {g : Proc H t u} {f : Proc H s t},
    g ∈ T.procs t u → f ∈ T.procs s t → ξ (g ∘ₗ f) = ξ g * ξ f
  /-- The deterministic effect is represented by marginalisation over the sample space. -/
  map_discard : ∀ (s) (l' : Λ T.I) (l : Λ s), ξ (discard : Proc H s T.I) l' l = 1
  /-- Empirical adequacy: a closed diagram is represented by its probability. -/
  map_scalar : ∀ {c : Proc H T.I T.I}, c ∈ T.procs T.I T.I →
    ∀ l' l : Λ T.I, ξ c l' l = (c 1).trace.re
  /-- Convex-linearity: mixtures are preserved. -/
  map_mix : ∀ {s t} {f g : Proc H s t} {p : ℝ}, 0 ≤ p → p ≤ 1 →
    f ∈ T.procs s t → g ∈ T.procs s t → ξ (p • f + (1 - p) • g) = p • ξ f + (1 - p) • ξ g
  /-- Convex-linearity: coarse-grainings are preserved. -/
  map_add : ∀ {s t} {f g : Proc H s t}, f ∈ T.procs s t → g ∈ T.procs s t →
    f + g ∈ T.procs s t → ξ (f + g) = ξ f + ξ g

namespace QuasiModel

variable {T : ProcessTheory H} {Λ : ι → Type*} [∀ s, Fintype (Λ s)] [∀ s, DecidableEq (Λ s)]

/-- A quasiprobabilistic model is *nonnegative* (a positive quasiprobabilistic model) if every
process of the theory is represented by a matrix with nonnegative entries, i.e. by a
substochastic map. Such a model is an ontological model of the GPT, equivalently a
generalised-noncontextual ontological model of the operational theory. -/
def IsNonneg (ξ : QuasiModel T Λ) : Prop :=
  ∀ ⦃s t⦄ ⦃f : Proc H s t⦄, f ∈ T.procs s t → ∀ l' l, 0 ≤ ξ.ξ f l' l

/-- The model `ξ` *is the frame representation* given by the minimal frames `R s`: every process
`f : s → t` of the theory is represented by `ξ f (λ' | λ) = tr (D_λ' f(F_λ))`
(Eq. (4) of the paper). -/
def IsFrameRep (ξ : QuasiModel T Λ) (R : ∀ s, FrameRep (H s) (Λ s)) : Prop :=
  ∀ ⦃s t⦄ ⦃f : Proc H s t⦄, f ∈ T.procs s t →
    ∀ l' l, ξ.ξ f l' l = ((R t).D l' * f ((R s).F l)).trace.re

/-! ### The structure theorem -/

/-- **Structure theorem** (arXiv:2005.07161, for subtheories of quantum theory). Every diagram-preserving quasiprobabilistic model of a full-dimensional
theory is an exact frame representation: for each system `s` there is a basis `F` of the
Hermitian operators with `tr F_λ = 1`, with dual basis `D`, such that every process `f` of the
theory is represented by `ξ f (λ' | λ) = tr (D_λ' f(F_λ))`. Moreover these frames are uniquely
determined by the model. -/
theorem existsUnique_frameRep (hT : T.IsGPT) (hfull : T.IsFullDimensional)
    (ξ : QuasiModel T Λ) : ∃! R : ∀ s, FrameRep (H s) (Λ s), ξ.IsFrameRep R := by
  sorry

/-- **Dimension corollary** of the structure theorem: the sample space of a system in a diagram-preserving
quasiprobabilistic model has as many elements as the dimension of the GPT state space; for a
quantum system of dimension `d` this is `d ^ 2`. -/
theorem card_eq (hT : T.IsGPT) (hfull : T.IsFullDimensional) (ξ : QuasiModel T Λ) (s : ι) :
    Fintype.card (Λ s) = Fintype.card (H s) ^ 2 := by
  obtain ⟨R, -, -⟩ := ξ.existsUnique_frameRep hT hfull
  exact (R s).card_eq

/-! ### States, effects and transformations in a frame representation -/

/-- In a frame representation, a state is represented by `ξ_ρ(λ) = tr (D_λ ρ)` (Eq. (5)). -/
theorem IsFrameRep.ξ_prep {ξ : QuasiModel T Λ} {R : ∀ s, FrameRep (H s) (Λ s)}
    (hR : ξ.IsFrameRep R) {s : ι} {ρ : Matrix (H s) (H s) ℂ} (hρ : ρ ∈ (T.subtheory s).states)
    (l : Λ s) (l₀ : Λ T.I) : ξ.ξ (prep ρ : Proc H T.I s) l l₀ = (R s).stateRep ρ l := by
  rw [hR hρ, prep_apply, (R T.I).trace_F, one_smul]
  rfl

/-- In a frame representation, an effect is represented by `ξ_E(λ) = tr (F_λ E)` (Eq. (5)). -/
theorem IsFrameRep.ξ_meas (hT : T.IsGPT) {ξ : QuasiModel T Λ} {R : ∀ s, FrameRep (H s) (Λ s)}
    (hR : ξ.IsFrameRep R) {s : ι} {E : Matrix (H s) (H s) ℂ} (hE : E ∈ (T.subtheory s).effects)
    (l₀ : Λ T.I) (l : Λ s) : ξ.ξ (meas E : Proc H s T.I) l₀ l = (R s).effectRep E l := by
  sorry

/-- In a frame representation, a transformation is represented by
`ξ_ℰ(λ'|λ) = tr (D_λ' ℰ(F_λ))` (Eq. (4)). -/
theorem IsFrameRep.ξ_trans {ξ : QuasiModel T Λ} {R : ∀ s, FrameRep (H s) (Λ s)}
    (hR : ξ.IsFrameRep R) {s : ι} {Φ : Proc H s s} (hΦ : Φ ∈ (T.subtheory s).transformations)
    (l' l : Λ s) : ξ.ξ Φ l' l = (R s).transRep Φ l' l :=
  hR hΦ l' l

/-- If a nonnegative quasiprobabilistic model is the frame representation given by `R`, then for
each system `s` the frame `R s` is nonnegative on the states, effects and transformations of
`s`. -/
theorem IsNonneg.frameRep (hT : T.IsGPT) {ξ : QuasiModel T Λ} (hξ : ξ.IsNonneg)
    {R : ∀ s, FrameRep (H s) (Λ s)} (hR : ξ.IsFrameRep R) (s : ι) :
    (R s).IsNonneg (T.subtheory s) := by
  obtain ⟨u⟩ := ξ.unique_I
  refine ⟨fun ρ hρ l => ?_, fun E hE l => ?_, fun Φ hΦ l' l => ?_⟩
  · rw [← hR.ξ_prep hρ l u.default]
    exact hξ hρ _ _
  · rw [← hR.ξ_meas hT hE u.default l]
    exact hξ hE _ _
  · rw [← hR.ξ_trans hΦ l' l]
    exact hξ hΦ _ _

/-! ### Converse -/

/-- **Converse to the structure theorem** (arXiv:2005.07161, "Converses to structure
theorems"): any choice of a
minimal frame for each system defines a diagram-preserving quasiprobabilistic model. -/
theorem exists_of_frameRep (hT : T.IsGPT) (hΛ : Nonempty (Unique (Λ T.I)))
    (R : ∀ s, FrameRep (H s) (Λ s)) : ∃ ξ : QuasiModel T Λ, ξ.IsFrameRep R := by
  sorry

end QuasiModel

end Stab
