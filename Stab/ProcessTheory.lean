import Mathlib

/-!
# Subtheories of quantum theory as process theories

The structure theorem of Schmid, Selby, Pusey and Spekkens (arXiv:2005.07161) is about
representations of a GPT, viewed as a *process theory*: a collection of systems and of processes
between them, closed under composition. This file sets up the (small) part of that framework
needed here, for subtheories of finite-dimensional quantum theory.

* Systems are indexed by a type `ι`; system `s` has Hilbert space `ℂ ^ (H s)`.
* A process from `s` to `t` is a linear map `Matrix (H s) (H s) ℂ →ₗ[ℂ] Matrix (H t) (H t) ℂ`
  (`Stab.Proc`). We use complex-linear maps on all operators; the GPT vector space of system `s`
  is the real vector space of Hermitian operators, of which this is the complexification.
* A `Stab.ProcessTheory` picks out a trivial system `I` and a set of processes for every pair of
  systems. States of `s` are the processes `I → s` (`Stab.prep`), effects are the processes
  `s → I` (`Stab.meas`), and the processes `I → I` are the scalars (probabilities).
* `Stab.ProcessTheory.IsGPT` collects the standing assumptions of arXiv:2005.07161 on the
  operational theory (closure under composition and mixtures, unique deterministic effect), and
  `Stab.ProcessTheory.IsFullDimensional` says that the states and the effects of every system
  span the Hermitian operators.

**Remark on quotienting.** A GPT is a *quotiented* operational theory: processes are identified
when they give the same statistics in every closed circuit of the theory. Here a process *is*
its linear map. For a full-dimensional subtheory of quantum theory these agree (two processes
of the theory are operationally equivalent iff they are the same linear map), so a function on
`Stab.Proc` is the same thing as a function on GPT processes; this is the case of interest.
-/

open Matrix

namespace Stab

universe u

/-! ### Some linear maps on operators -/

section Maps

variable {A B : Type*}

/-- The superoperator `ρ ↦ K ρ K†` with Kraus operator `K`. For a unitary `U` this is the
unitary superoperator `𝒰(·) = U (·) U†` of the paper. -/
def superop [Fintype A] (K : Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun ρ := K * ρ * Kᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp

@[simp] theorem superop_apply [Fintype A] (K ρ : Matrix A A ℂ) : superop K ρ = K * ρ * Kᴴ := rfl

theorem superop_mul [Fintype A] (K L : Matrix A A ℂ) :
    superop (K * L) = superop K ∘ₗ superop L := by
  ext ρ : 1
  simp [Matrix.mul_assoc]

@[simp] theorem superop_one [Fintype A] [DecidableEq A] :
    superop (1 : Matrix A A ℂ) = LinearMap.id := by
  ext ρ : 1
  simp

/-- "Discard, then prepare `ρ`": the map `M ↦ tr M • ρ`. When the input system is trivial this
is the state `ρ`, viewed as a process from the trivial system. -/
def prep [Fintype A] (ρ : Matrix B B ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun M := M.trace • ρ
  map_add' M N := by simp [add_smul]
  map_smul' c M := by simp [mul_smul]

@[simp] theorem prep_apply [Fintype A] (ρ : Matrix B B ℂ) (M : Matrix A A ℂ) :
    prep ρ M = M.trace • ρ := rfl

/-- "Measure the effect `E`": the map `M ↦ tr (E M) • 1`. When the output system is trivial this
is the effect `E`, viewed as a process to the trivial system. -/
def meas [Fintype A] [DecidableEq B] (E : Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun M := (E * M).trace • 1
  map_add' M N := by simp [Matrix.mul_add, add_smul]
  map_smul' c M := by simp [mul_smul]

@[simp] theorem meas_apply [Fintype A] [DecidableEq B] (E M : Matrix A A ℂ) :
    (meas E M : Matrix B B ℂ) = (E * M).trace • 1 := rfl

/-- The discarding map `M ↦ tr M • 1`; to the trivial system this is the deterministic (unit)
effect. -/
abbrev discard [Fintype A] [DecidableEq A] [DecidableEq B] :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
  meas 1

end Maps

/-! ### Single-system view -/

/-- The states, effects and transformations of a single system with Hilbert space `ℂ ^ H`, in
some subtheory of quantum theory. See `Stab.ProcessTheory.subtheory`. -/
structure Subtheory (H : Type*) where
  /-- The (possibly subnormalised) states, as density operators. -/
  states : Set (Matrix H H ℂ)
  /-- The effects, as POVM elements. -/
  effects : Set (Matrix H H ℂ)
  /-- The transformations, as (completely positive) linear maps on operators. -/
  transformations : Set (Matrix H H ℂ →ₗ[ℂ] Matrix H H ℂ)

/-- The subtheory obtained by adding one more state `ρ` to the subtheory `T`. -/
def Subtheory.adjoinState {H : Type*} (T : Subtheory H) (ρ : Matrix H H ℂ) : Subtheory H where
  states := insert ρ T.states
  effects := T.effects
  transformations := T.transformations

/-! ### Process theories -/

section ProcessTheory

variable {ι : Type*} (H : ι → Type*)

/-- Processes from system `s` to system `t`: linear maps from operators on `ℂ ^ (H s)` to
operators on `ℂ ^ (H t)`. -/
abbrev Proc (s t : ι) : Type _ := Matrix (H s) (H s) ℂ →ₗ[ℂ] Matrix (H t) (H t) ℂ

/-- A (sub-)process theory of quantum theory on the family of systems `H`: a trivial system `I`
and, for every pair of systems, a set of processes. The closure conditions are in
`Stab.ProcessTheory.IsGPT`. -/
structure ProcessTheory where
  /-- The trivial system. -/
  I : ι
  /-- The processes of the theory from system `s` to system `t`. -/
  procs : ∀ s t : ι, Set (Proc H s t)

variable {H} [∀ s, Fintype (H s)] [∀ s, DecidableEq (H s)]

namespace ProcessTheory

/-- The states, effects and transformations of the system `s` in the process theory `T`: the
states are the processes from the trivial system, the effects are the processes to the trivial
system. -/
def subtheory (T : ProcessTheory H) (s : ι) : Subtheory (H s) where
  states := {ρ | (prep ρ : Proc H T.I s) ∈ T.procs T.I s}
  effects := {E | (meas E : Proc H s T.I) ∈ T.procs s T.I}
  transformations := T.procs s s

/-- The standing assumptions of arXiv:2005.07161 on the operational theory, for a subtheory of
quantum theory: it is a process theory (closed under sequential composition, with identities)
with a trivial system, it contains the deterministic effect (discarding) of every system, it is
closed under mixtures, and its processes are Hermiticity-preserving. -/
structure IsGPT (T : ProcessTheory H) : Prop where
  /-- The trivial system has a one-dimensional Hilbert space. -/
  unique_I : Nonempty (Unique (H T.I))
  id_mem : ∀ s, (LinearMap.id : Proc H s s) ∈ T.procs s s
  comp_mem : ∀ {s t u} {g : Proc H t u} {f : Proc H s t},
    g ∈ T.procs t u → f ∈ T.procs s t → g ∘ₗ f ∈ T.procs s u
  zero_mem : ∀ s t, (0 : Proc H s t) ∈ T.procs s t
  /-- Arbitrary mixtures. -/
  mix_mem : ∀ {s t} {f g : Proc H s t} {p : ℝ}, 0 ≤ p → p ≤ 1 →
    f ∈ T.procs s t → g ∈ T.procs s t → p • f + (1 - p) • g ∈ T.procs s t
  /-- The deterministic effect. -/
  discard_mem : ∀ s, (discard : Proc H s T.I) ∈ T.procs s T.I
  isHermitian : ∀ {s t} {f : Proc H s t}, f ∈ T.procs s t →
    ∀ M : Matrix (H s) (H s) ℂ, M.IsHermitian → (f M).IsHermitian

/-- The theory is *full-dimensional*: for every system, the states span the real vector space of
Hermitian operators, and so do the effects. (For a subtheory of quantum theory closed under
parallel composition, this is what tomographic locality of the associated GPT amounts to.) -/
structure IsFullDimensional (T : ProcessTheory H) : Prop where
  span_states : ∀ (s) (M : Matrix (H s) (H s) ℂ), M.IsHermitian →
    M ∈ Submodule.span ℝ (T.subtheory s).states
  span_effects : ∀ (s) (M : Matrix (H s) (H s) ℂ), M.IsHermitian →
    M ∈ Submodule.span ℝ (T.subtheory s).effects

end ProcessTheory

end ProcessTheory

/-! ### Theories of a single system -/

/-- The two systems of a process theory describing a single system: the trivial system `I` and
the system `S` itself. -/
inductive Sys : Type
  | I
  | S
  deriving DecidableEq

/-- The Hilbert space labels of the two systems of a single-system theory: `PUnit` for the
trivial system and `H` for the system itself. The same construction is used for sample
spaces. -/
@[reducible] def Sys.space (H : Type u) : Sys → Type u
  | .I => PUnit
  | .S => H

instance Sys.instFintypeSpace {H : Type u} [Fintype H] : ∀ s, Fintype (Sys.space H s)
  | .I => inferInstanceAs (Fintype PUnit)
  | .S => inferInstanceAs (Fintype H)

instance Sys.instDecidableEqSpace {H : Type u} [DecidableEq H] : ∀ s, DecidableEq (Sys.space H s)
  | .I => inferInstanceAs (DecidableEq PUnit)
  | .S => inferInstanceAs (DecidableEq H)

end Stab
