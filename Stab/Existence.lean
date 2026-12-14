import Stab.MultiParticle

/-!
# Gross's representation is nonnegative (Theorem 1(a), existence)

In odd dimension, Gross's representation is a nonnegative and diagram-preserving
quasiprobability representation of the stabilizer subtheory. This direction of Theorem 1(a) is
due to Gross (J. Math. Phys. 47, 122107 (2006)); the paper takes it as known. It is stated here
for frame representations and for quasiprobability representations, in the single- and
multi-particle cases.
-/

open Matrix

namespace Stab

set_option linter.unusedSectionVars false

variable {d : ℕ} [NeZero d]

namespace Existence

theorem two_mul_inv_two (hd : Odd d) : (2 : ZMod d) * 2⁻¹ = 1 := by
  have := ZMod.coe_mul_inv_eq_one (n := d) 2 (Nat.coprime_two_left.mpr hd)
  simpa using this

theorem ω_mul_ω_neg (x : ZMod d) : ω x * ω (-x) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

theorem natCast_d_ne_zero : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)

theorem symp_self (a : PhaseSpace d) : symp a a = 0 := by
  unfold symp; ring

theorem grossW_mul (hd : Odd d) (x y : PhaseSpace d) :
    grossW x * grossW y = ω (2⁻¹ * symp x y) • grossW (x + y) := by
  have h2 := two_mul_inv_two hd
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [grossW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, W_mul_W, Prod.mk_add_mk]
  congr 1
  simp only [← AddChar.map_add_eq_mul]
  congr 1
  unfold symp
  simp only
  linear_combination (x2 * y1) * h2

@[simp] theorem grossW_zero : grossW (0 : PhaseSpace d) = 1 := by
  simp [grossW]

theorem grossW_mul_grossW_neg (hd : Odd d) (x : PhaseSpace d) :
    grossW x * grossW (-x) = 1 := by
  rw [grossW_mul hd]
  have : symp x (-x) = 0 := by unfold symp; simp; ring
  simp [this]

theorem grossW_mul_conjTranspose (hd : Odd d) (x : PhaseSpace d) :
    grossW x * (grossW x)ᴴ = 1 := by
  rw [grossW_conjTranspose hd, grossW_mul_grossW_neg hd]

theorem grossW_conjTranspose_mul (hd : Odd d) (x : PhaseSpace d) :
    (grossW x)ᴴ * grossW x = 1 := by
  rw [grossW_conjTranspose hd]
  simpa using grossW_mul_grossW_neg hd (-x)

/-- `tr (A_m W^G_b) = ω (-[m, b])`. -/
theorem trace_phasePoint_mul_grossW (hd : Odd d) (m b : PhaseSpace d) :
    (phasePoint m * grossW b).trace = ω (-symp m b) := by
  rw [grossW, Matrix.mul_smul, Matrix.trace_smul, trace_phasePoint_mul_W hd, smul_eq_mul,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem trace_grossW_mul_conjTranspose (u v : PhaseSpace d) :
    (grossW u * (grossW v)ᴴ).trace = if u = v then (d : ℂ) else 0 := by
  simp only [grossW, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, trace_W_mul_W_conjTranspose, star_ω, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    simp
  · simp

/-- Covariance for Gross's Weyl operators: `W^G_b A_l = A_{l+b} W^G_b`. -/
theorem grossW_mul_phasePoint (hd : Odd d) (b l : PhaseSpace d) :
    grossW b * phasePoint l = phasePoint (l + b) * grossW b := by
  have hc := W_conj_phasePoint hd l b
  have hu : (W b)ᴴ * W b = 1 := by
    have := W_mem_unitaryGroup b
    rw [Matrix.mem_unitaryGroup_iff'] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  simp only [grossW, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [← hc, Matrix.mul_assoc, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- Expansion of the phase point operators in Gross's Weyl operators. -/
theorem phasePoint_eq_sum (hd : Odd d) (m : PhaseSpace d) :
    phasePoint m = (d : ℂ)⁻¹ • ∑ b : PhaseSpace d, ω (-symp m b) • grossW (-b) := by
  rw [phasePoint]
  simp only [grossW_conjTranspose hd]

/-- `W_a W^G_b = ω ([a, b]) W^G_b W_a`. -/
theorem W_mul_grossW (a b : PhaseSpace d) :
    W a * grossW b = ω (symp a b) • (grossW b * W a) := by
  have hc := W_conj_W a.1 a.2 b.1 b.2
  have hu : (W a)ᴴ * W a = 1 := by
    have := W_mem_unitaryGroup a
    rw [Matrix.mem_unitaryGroup_iff'] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  have : W a * W b = ω (symp a b) • (W b * W a) := by
    have h' := congrArg (· * W a) hc
    simp only [Matrix.mul_assoc, hu, Matrix.mul_one, Matrix.smul_mul] at h'
    simpa [symp] using h'
  simp only [grossW, Matrix.mul_smul, Matrix.smul_mul, this, smul_comm (ω (symp a b))]


/-- A sum of a multiplicative function over a finite set closed under addition is either the
cardinality of the set or zero. -/
theorem sum_mult_eq {G : Type*} [AddCommGroup G] [DecidableEq G] (s : Finset G)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) (φ : G → ℂ)
    (hφ : ∀ x ∈ s, ∀ y ∈ s, φ (x + y) = φ x * φ y) :
    (∀ x ∈ s, φ x = 1) ∧ ∑ x ∈ s, φ x = s.card ∨ ∑ x ∈ s, φ x = 0 := by
  by_cases h : ∀ x ∈ s, φ x = 1
  · left
    refine ⟨h, ?_⟩
    rw [Finset.sum_congr rfl h]
    simp
  · right
    push Not at h
    obtain ⟨x₀, hx₀, hne⟩ := h
    have himg : s.image (x₀ + ·) = s := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact hs _ hx₀ _ hz
      · rw [Finset.card_image_of_injective _ (add_right_injective x₀)]
    have hsum : ∑ x ∈ s, φ x = φ x₀ * ∑ x ∈ s, φ x := by
      conv_lhs => rw [← himg]
      rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => hφ _ hx₀ _ hx
    have : (1 - φ x₀) * ∑ x ∈ s, φ x = 0 := by rw [sub_mul, one_mul, ← hsum, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h).symm hne
    · exact h

theorem sum_mult_nonneg {G : Type*} [AddCommGroup G] [DecidableEq G] (s : Finset G)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) (φ : G → ℂ)
    (hφ : ∀ x ∈ s, ∀ y ∈ s, φ (x + y) = φ x * φ y) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ x ∈ s, φ x = r := by
  rcases sum_mult_eq s hs φ hφ with ⟨-, h⟩ | h
  · exact ⟨s.card, by positivity, by rw [h]; simp⟩
  · exact ⟨0, le_rfl, by rw [h]; simp⟩

/-- `∑_k ω (k t) = d δ_{t,0}`. -/
theorem sum_ω_mul (t : ZMod d) :
    ∑ k : ZMod d, ω (k * t) = if t = 0 then (d : ℂ) else 0 := by
  classical
  split_ifs with ht
  · subst ht; simp [ZMod.card]
  · rcases sum_mult_eq Finset.univ (by simp) (fun k : ZMod d => ω (k * t))
      (fun x _ y _ => by simp [add_mul, AddChar.map_add_eq_mul]) with ⟨h, -⟩ | h
    · exfalso
      have := h 1 (Finset.mem_univ _)
      rw [one_mul, ω_eq_one_iff] at this
      exact ht this
    · exact h

/-- `∑_b ω ([w, b]) = d² δ_{w,0}`. -/
theorem sum_ω_symp (w : PhaseSpace d) :
    ∑ b : PhaseSpace d, ω (symp w b) = if w = 0 then (d : ℂ) ^ 2 else 0 := by
  classical
  split_ifs with hw
  · subst hw; simp [symp, ZMod.card]; ring
  · rcases sum_mult_eq Finset.univ (by simp) (fun b : PhaseSpace d => ω (symp w b))
      (fun x _ y _ => by
        simp only [← AddChar.map_add_eq_mul]; congr 1; simp [symp]; ring) with ⟨h, -⟩ | h
    · exfalso
      apply hw
      have h1 := h (0, 1) (Finset.mem_univ _)
      have h2 := h (1, 0) (Finset.mem_univ _)
      simp only [symp, ω_eq_one_iff] at h1 h2
      ext <;> simp_all
    · exact h


/-- `M` lies in the convex cone generated by the family `F`. -/
def InCone {ι H : Type*} [Fintype ι] (F : ι → Matrix H H ℂ) (M : Matrix H H ℂ) : Prop :=
  ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ M = ∑ i, (r i : ℂ) • F i

namespace InCone
variable {ι H : Type*} [Fintype ι] {F : ι → Matrix H H ℂ}

theorem zero : InCone F 0 := ⟨0, fun _ => le_rfl, by simp⟩

theorem mem (i : ι) [DecidableEq ι] : InCone F (F i) :=
  ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp⟩

theorem add {M N : Matrix H H ℂ} (hM : InCone F M) (hN : InCone F N) : InCone F (M + N) := by
  obtain ⟨r, hr, rfl⟩ := hM
  obtain ⟨s, hs, rfl⟩ := hN
  exact ⟨r + s, fun i => add_nonneg (hr i) (hs i), by
    simp [add_smul, Finset.sum_add_distrib]⟩

theorem smul {M : Matrix H H ℂ} (hM : InCone F M) {p : ℝ} (hp : 0 ≤ p) :
    InCone F ((p : ℂ) • M) := by
  obtain ⟨r, hr, rfl⟩ := hM
  exact ⟨p • r, fun i => mul_nonneg hp (hr i), by
    simp only [Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]⟩

theorem sum {κ : Type*} (s : Finset κ) {M : κ → Matrix H H ℂ} (h : ∀ k ∈ s, InCone F (M k)) :
    InCone F (∑ k ∈ s, M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact add (h k (Finset.mem_insert_self _ _))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

/-- Linear images. -/
theorem map {ι' H' : Type*} [Fintype ι'] {F' : ι' → Matrix H' H' ℂ}
    (f : Matrix H H ℂ →ₗ[ℂ] Matrix H' H' ℂ) (hf : ∀ i, InCone F' (f (F i)))
    {M : Matrix H H ℂ} (hM : InCone F M) : InCone F' (f M) := by
  obtain ⟨r, hr, rfl⟩ := hM
  rw [map_sum]
  refine sum _ fun i _ => ?_
  rw [LinearMap.map_smul]
  exact smul (hf i) (hr i)

end InCone

/-- Coefficients of an element of the cone of phase point operators. -/
theorem InCone.trace_phasePoint (hd : Odd d) {M : QuditOp d} (hM : InCone phasePoint M)
    (m : PhaseSpace d) : ∃ r : ℝ, 0 ≤ r ∧ (phasePoint m * M).trace = (r : ℂ) := by
  classical
  obtain ⟨r, hr, rfl⟩ := hM
  refine ⟨d * r m, mul_nonneg (by positivity) (hr m), ?_⟩
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    trace_phasePoint_mul_phasePoint hd, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [mul_comm]

/-- Criterion for membership in the cone of phase point operators. -/
theorem inCone_phasePoint_of (hd : Odd d) {M : QuditOp d}
    (h : ∀ m, ∃ r : ℝ, 0 ≤ r ∧ (phasePoint m * M).trace = (r : ℂ)) : InCone phasePoint M := by
  obtain ⟨R, hF, hD⟩ := exists_grossRep hd
  choose r hr hrM using h
  refine ⟨fun m => (d : ℝ)⁻¹ * r m, fun m => mul_nonneg (by positivity) (hr m), ?_⟩
  conv_lhs => rw [R.eq_sum_trace_D_mul_smul_F M]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hF, hD, Matrix.smul_mul, Matrix.trace_smul, hrM]
  simp


theorem InCone.smul_real {ι H : Type*} [Fintype ι] {F : ι → Matrix H H ℂ} {M : Matrix H H ℂ}
    (hM : InCone F M) {p : ℝ} (hp : 0 ≤ p) : InCone F (p • M) := by
  rw [← Complex.coe_smul]; exact hM.smul hp

/-! ### The generators -/

theorem symp_add_right (a b c : PhaseSpace d) : symp a (b + c) = symp a b + symp a c := by
  simp only [symp, Prod.fst_add, Prod.snd_add]; ring

theorem symp_add_left (a b c : PhaseSpace d) : symp (a + b) c = symp a c + symp b c := by
  simp only [symp, Prod.fst_add, Prod.snd_add]; ring

theorem W_eq_smul_grossW (a : PhaseSpace d) : W a = ω (2⁻¹ * a.1 * a.2) • grossW a := by
  rw [grossW, smul_smul, ← AddChar.map_add_eq_mul]; simp

theorem grossW_ne_zero (hd : Odd d) (b : PhaseSpace d) : grossW b ≠ 0 := by
  intro h
  have := grossW_mul_conjTranspose hd b
  rw [h, Matrix.zero_mul] at this
  exact zero_ne_one this

/-- Distinct Weyl operators are not proportional. -/
theorem smul_grossW_inj {x y : ℂ} {u v : PhaseSpace d} (hx : x ≠ 0)
    (h : x • grossW u = y • grossW v) : u = v ∧ x = y := by
  have h' := congrArg (fun M => (M * (grossW u)ᴴ).trace) h
  simp only [Matrix.smul_mul, Matrix.trace_smul, trace_grossW_mul_conjTranspose,
    smul_eq_mul] at h'
  by_cases huv : v = u
  · subst huv
    simp only [↓reduceIte] at h'
    exact ⟨rfl, mul_right_cancel₀ natCast_d_ne_zero h'⟩
  · simp only [huv, ↓reduceIte, mul_zero] at h'
    exact absurd h' (mul_ne_zero hx natCast_d_ne_zero)

theorem ω_two_inv_sq (hd : Odd d) (x : ZMod d) : ω (2⁻¹ * x) * ω (2⁻¹ * x) = ω x := by
  rw [← AddChar.map_add_eq_mul]
  congr 1
  linear_combination x * two_mul_inv_two hd

theorem ω_ne_zero (x : ZMod d) : ω x ≠ 0 := by
  intro h; have := ω_mul_ω_neg x; rw [h, zero_mul] at this; exact zero_ne_one this

theorem clifford_inCone (hd : Odd d) {U : QuditOp d}
    (hU : IsClifford (W : PhaseSpace d → QuditOp d) U) (l : PhaseSpace d) :
    InCone phasePoint (U * phasePoint l * Uᴴ) := by
  classical
  have hUU : Uᴴ * U = 1 := by
    have := hU.1; rw [Matrix.mem_unitaryGroup_iff'] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  have hG : ∀ b : PhaseSpace d, ∃ b' : PhaseSpace d, ∃ χ : ℂ, U * grossW b * Uᴴ = χ • grossW b' := by
    intro b
    obtain ⟨a', c, h⟩ := hU.2 b
    refine ⟨a', ω (-(2⁻¹ * b.1 * b.2)) * c * ω (2⁻¹ * a'.1 * a'.2), ?_⟩
    rw [grossW, Matrix.mul_smul, Matrix.smul_mul, h, W_eq_smul_grossW a', smul_smul, smul_smul]
  choose S χ hSχ using hG
  have hconj : ∀ X Y : QuditOp d, U * (X * Y) * Uᴴ = (U * X * Uᴴ) * (U * Y * Uᴴ) := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
  have hχ0 : ∀ b, χ b ≠ 0 := by
    intro b hb
    have h := hSχ b
    rw [hb, zero_smul] at h
    apply grossW_ne_zero hd b
    have : Uᴴ * (U * grossW b * Uᴴ) * U = grossW b := by
      simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [← this, h]; simp
  -- the product rule, transported by `U`
  have key : ∀ b b', S (b + b') = S b + S b' ∧
      χ b * χ b' * ω (2⁻¹ * symp (S b) (S b')) = ω (2⁻¹ * symp b b') * χ (b + b') := by
    intro b b'
    have h := hconj (grossW b) (grossW b')
    rw [grossW_mul hd, Matrix.mul_smul, Matrix.smul_mul, hSχ, hSχ, hSχ, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, grossW_mul hd, smul_smul, smul_smul] at h
    obtain ⟨h1, h2⟩ := smul_grossW_inj (mul_ne_zero (ω_ne_zero _) (hχ0 _)) h
    exact ⟨h1, h2.symm⟩
  have hS : ∀ b b', S (b + b') = S b + S b' := fun b b' => (key b b').1
  have hmul : ∀ b b', χ (b + b') = χ b * χ b' := by
    intro b b'
    have e1 := (key b b').2
    have e2 := (key b' b).2
    rw [add_comm b' b] at e2
    have hs1 : symp (S b') (S b) = - symp (S b) (S b') := by unfold symp; ring
    have hs2 : symp b' b = - symp b b' := by unfold symp; ring
    rw [hs1, hs2, mul_neg, mul_neg] at e2
    set α := ω (2⁻¹ * symp (S b) (S b'))
    set β := ω (2⁻¹ * symp b b')
    set α' := ω (-(2⁻¹ * symp (S b) (S b')))
    set β' := ω (-(2⁻¹ * symp b b'))
    have hα : α * α' = 1 := ω_mul_ω_neg _
    have hβ : β * β' = 1 := ω_mul_ω_neg _
    have hK : χ b * χ b' ≠ 0 := mul_ne_zero (hχ0 b) (hχ0 b')
    have h3 : (χ b * χ b') * (α * β' - α' * β) = 0 := by
      linear_combination β' * e1 - β * e2
    have h4 : α * β' = α' * β := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hK)
    have h5 : α * α = β * β := by
      linear_combination (-α ^ 2) * hβ + (α * β) * h4 + β ^ 2 * hα
    rw [ω_two_inv_sq hd, ω_two_inv_sq hd] at h5
    have h6 : symp (S b) (S b') = symp b b' := ω_injective h5
    have h7 : α = β := by simp only [α, β, h6]
    rw [h7] at e1
    rw [mul_comm] at e1
    exact (mul_left_cancel₀ (ω_ne_zero _) e1).symm
  -- the trace computation
  refine inCone_phasePoint_of hd fun m => ?_
  have hexp : U * phasePoint l * Uᴴ = (d : ℂ)⁻¹ • ∑ b : PhaseSpace d,
      (ω (-symp l b) * χ (-b)) • grossW (S (-b)) := by
    rw [phasePoint_eq_sum hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hSχ, smul_smul]
  rw [hexp, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_phasePoint_mul_grossW hd, smul_eq_mul]
  obtain ⟨r, hr, hsum⟩ := sum_mult_nonneg Finset.univ (by simp)
    (fun b : PhaseSpace d => ω (-symp l b) * χ (-b) * ω (-symp m (S (-b))))
    (fun x _ y _ => by
      simp only [neg_add, hmul, hS, symp_add_right, AddChar.map_add_eq_mul]
      ring)
  refine ⟨(d : ℝ)⁻¹ * r, mul_nonneg (by positivity) hr, ?_⟩
  rw [hsum]
  push_cast
  ring


theorem trace_mul_vecMulVec {n : Type*} [Fintype n] (M : Matrix n n ℂ) (u v : n → ℂ) :
    (M * vecMulVec u v).trace = v ⬝ᵥ (M *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem dotProduct_unitary {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : Mᴴ * M = 1)
    (u v : n → ℂ) : star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = star u ⬝ᵥ v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM,
    Matrix.one_mulVec]

theorem W_conjTranspose_mul_self (a : PhaseSpace d) : (W a)ᴴ * W a = 1 := by
  have := W_mem_unitaryGroup a
  rw [Matrix.mem_unitaryGroup_iff'] at this
  simpa [Matrix.star_eq_conjTranspose] using this

theorem prep_inCone (hd : Odd d) {ρ : QuditOp d}
    (hρ : IsPureStabilizerState (W : PhaseSpace d → QuditOp d) ρ) : InCone phasePoint ρ := by
  classical
  obtain ⟨ψ, S₀, c, hnorm, rfl, huniq⟩ := hρ
  set g : PhaseSpace d → ℂ := fun b => star ψ ⬝ᵥ (grossW b *ᵥ ψ) with hg
  have hψ0 : ψ ≠ 0 := by rintro rfl; simp at hnorm
  have hS₀ : ∀ a ∈ S₀, W a *ᵥ ψ = c a • ψ :=
    (huniq ψ).mpr ⟨1, by simp⟩
  have hc : ∀ a ∈ S₀, star (c a) * c a = 1 := by
    intro a ha
    have := dotProduct_unitary (W_conjTranspose_mul_self a) ψ ψ
    rw [hS₀ a ha, hnorm, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hnorm, mul_one] at this
    exact this
  -- outside the stabilizer, the expectation values vanish
  have hout : ∀ b, (¬ ∃ z : ℂ, grossW b *ᵥ ψ = z • ψ) → g b = 0 := by
    intro b hb
    have : ¬ ∀ a ∈ S₀, W a *ᵥ (grossW b *ᵥ ψ) = c a • (grossW b *ᵥ ψ) := by
      rw [huniq]; rintro ⟨z, hz⟩; exact hb ⟨z, hz⟩
    push Not at this
    obtain ⟨a, ha, hne⟩ := this
    have hcomm : W a *ᵥ (grossW b *ᵥ ψ) = (ω (symp a b) * c a) • (grossW b *ᵥ ψ) := by
      rw [Matrix.mulVec_mulVec, W_mul_grossW, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        hS₀ a ha, Matrix.mulVec_smul, smul_smul]
    have hω : ω (symp a b) ≠ 1 := by
      intro h; rw [h, one_mul] at hcomm; exact hne hcomm
    have := dotProduct_unitary (W_conjTranspose_mul_self a) ψ (grossW b *ᵥ ψ)
    rw [hcomm, hS₀ a ha, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at this
    have h2 : (ω (symp a b) - 1) * g b = 0 := by
      simp only [hg]
      linear_combination this - (ω (symp a b) * (star ψ ⬝ᵥ (grossW b *ᵥ ψ))) * hc a ha
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hω)
  -- inside the stabilizer
  have hin : ∀ b (z : ℂ), grossW b *ᵥ ψ = z • ψ → grossW b *ᵥ ψ = g b • ψ := by
    intro b z hz
    have : g b = z := by simp only [hg, hz, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
    rw [this]; exact hz
  have hinv : ∀ b, grossW (-b) * grossW b = 1 := fun b => by
    simpa using grossW_mul_grossW_neg hd (-b)
  have hne : ∀ b (z : ℂ), grossW b *ᵥ ψ = z • ψ → g b ≠ 0 := by
    intro b z hz h0
    have h1 := hin b z hz
    rw [h0, zero_smul] at h1
    apply hψ0
    have : grossW (-b) *ᵥ (grossW b *ᵥ ψ) = ψ := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    rw [← this, h1, Matrix.mulVec_zero]
  have hGadd : ∀ b b' : PhaseSpace d, grossW (b + b') = ω (-(2⁻¹ * symp b b')) • (grossW b * grossW b') := by
    intro b b'
    rw [grossW_mul hd, smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one, one_smul]
  set Mset := Finset.univ.filter (fun b : PhaseSpace d => ∃ z : ℂ, grossW b *ᵥ ψ = z • ψ)
    with hMset
  have hmem : ∀ b, b ∈ Mset ↔ ∃ z : ℂ, grossW b *ᵥ ψ = z • ψ := fun b => by simp [hMset]
  have hadd : ∀ b ∈ Mset, ∀ b' ∈ Mset,
      grossW (b + b') *ᵥ ψ = (ω (-(2⁻¹ * symp b b')) * (g b' * g b)) • ψ := by
    intro b hb b' hb'
    obtain ⟨z, hz⟩ := (hmem b).mp hb
    obtain ⟨z', hz'⟩ := (hmem b').mp hb'
    rw [hGadd, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hin b' z' hz', Matrix.mulVec_smul,
      hin b z hz, smul_smul, smul_smul, mul_assoc]
  have hclosed : ∀ b ∈ Mset, ∀ b' ∈ Mset, b + b' ∈ Mset := fun b hb b' hb' =>
    (hmem _).mpr ⟨_, hadd b hb b' hb'⟩
  have hgadd : ∀ b ∈ Mset, ∀ b' ∈ Mset, g (b + b') = ω (-(2⁻¹ * symp b b')) * (g b' * g b) := by
    intro b hb b' hb'
    simp only [hg]
    rw [hadd b hb b' hb', dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  have hmult : ∀ b ∈ Mset, ∀ b' ∈ Mset, g (b + b') = g b * g b' := by
    intro b hb b' hb'
    have e1 := hgadd b hb b' hb'
    have e2 := hgadd b' hb' b hb
    rw [add_comm b' b] at e2
    have hs : symp b' b = - symp b b' := by unfold symp; ring
    rw [hs] at e2
    obtain ⟨z, hz⟩ := (hmem b).mp hb
    obtain ⟨z', hz'⟩ := (hmem b').mp hb'
    have hP : g b' * g b ≠ 0 := mul_ne_zero (hne b' z' hz') (hne b z hz)
    have h3 : ω (-(2⁻¹ * symp b b')) = ω (-(2⁻¹ * -symp b b')) := by
      apply mul_right_cancel₀ hP
      linear_combination e2 - e1
    have h4 : ω (symp b b') = 1 := by
      rw [← ω_two_inv_sq hd]
      have := ω_mul_ω_neg (2⁻¹ * symp b b')
      rw [h3, show -(2⁻¹ * -symp b b') = 2⁻¹ * symp b b' by ring] at this
      exact this
    rw [ω_eq_one_iff] at h4
    rw [e1, h4]; simp; ring
  -- the Wigner function is a character sum over the stabilizer
  refine inCone_phasePoint_of hd fun m => ?_
  rw [phasePoint_eq_sum hd, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, trace_mul_vecMulVec, smul_eq_mul]
  have hsum : ∑ b : PhaseSpace d, ω (-symp m b) * (star ψ ⬝ᵥ (grossW (-b) *ᵥ ψ)) =
      ∑ b ∈ Mset, ω (symp m b) * g b := by
    rw [← Equiv.sum_comp (Equiv.neg (PhaseSpace d))]
    have hsn : ∀ b : PhaseSpace d, symp m (-b) = - symp m b := fun b => by
      simp only [symp, Prod.fst_neg, Prod.snd_neg]; ring
    simp only [Equiv.neg_apply, neg_neg, hsn]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rfl
    · have := hout b h
      simp only [hg] at this
      rw [this, mul_zero]
  rw [hsum]
  obtain ⟨r, hr, hr'⟩ := sum_mult_nonneg Mset hclosed (fun b => ω (symp m b) * g b)
    (fun x hx y hy => by
      simp only [symp_add_right, AddChar.map_add_eq_mul, hmult x hx y hy]; ring)
  refine ⟨(d : ℝ)⁻¹ * r, mul_nonneg (by positivity) hr, ?_⟩
  rw [hr']; push_cast; ring

theorem measure_inCone (hd : Odd d) {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) (l : PhaseSpace d) :
    InCone phasePoint (P * phasePoint l * Pᴴ) := by
  sorry

/-! ### The induction -/

/-- Gross's frame on the two systems: `1` on the trivial system, `A_a` on the qudit. -/
noncomputable def grossFrame :
    ∀ s : Sys, Sys.space (PhaseSpace d) s → Matrix (Sys.space (ZMod d) s) (Sys.space (ZMod d) s) ℂ
  | .I => fun _ => 1
  | .S => phasePoint

theorem trace_one_punit : (1 : Matrix PUnit PUnit ℂ).trace = 1 := by
  simp [Matrix.trace]

theorem stabProc_inCone (hd : Odd d) {s t : Sys} {f : Proc (Sys.space (ZMod d)) s t}
    (hf : IsStabilizerProc (W : PhaseSpace d → QuditOp d) f) (l : Sys.space (PhaseSpace d) s) :
    InCone (grossFrame t) (f (grossFrame s l)) := by
  induction hf with
  | prep hρ =>
    show InCone phasePoint ((1 : Matrix PUnit PUnit ℂ).trace • _)
    rw [trace_one_punit, one_smul]
    exact prep_inCone hd hρ
  | clifford hU => exact clifford_inCone hd hU l
  | measure hP => exact measure_inCone hd hP l
  | discard =>
    show InCone (fun _ : PUnit => (1 : Matrix PUnit PUnit ℂ)) ((1 * phasePoint l).trace • 1)
    rw [Matrix.one_mul, trace_phasePoint hd, one_smul]
    exact InCone.mem PUnit.unit
  | id s =>
    classical
    exact InCone.mem l
  | comp hg hf ihg ihf =>
    exact InCone.map _ ihg (ihf l)
  | mix hp₀ hp₁ hf hg ihf ihg =>
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    exact (ihf l).smul_real hp₀ |>.add ((ihg l).smul_real (by linarith))


theorem inCone_unit {M : Matrix PUnit PUnit ℂ} (h : InCone (fun _ : PUnit => (1 : Matrix PUnit PUnit ℂ)) M) :
    ∃ r : ℝ, 0 ≤ r ∧ M PUnit.unit PUnit.unit = r := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r PUnit.unit, hr _, by simp⟩

/-- The (unique) frame representation of the trivial system. -/
noncomputable def unitFrameRep : FrameRep PUnit PUnit where
  F _ := 1
  D _ := 1
  F_isHermitian _ := Matrix.isHermitian_one
  D_isHermitian _ := Matrix.isHermitian_one
  span_F M hM := by
    have h1 : M = ((M PUnit.unit PUnit.unit).re : ℂ) • (1 : Matrix PUnit PUnit ℂ) := by
      have := hM.apply PUnit.unit PUnit.unit
      have hre : ((M PUnit.unit PUnit.unit).re : ℂ) = M PUnit.unit PUnit.unit := by
        rw [← Complex.conj_eq_iff_re]; exact this
      ext i j
      simp [hre]
    rw [h1, Complex.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨PUnit.unit, rfl⟩)
  trace_F _ := trace_one_punit
  trace_D_mul_F _ _ := by simp

/-- Gross's representation on the two systems of the single-qudit theory. -/
noncomputable def grossRepSys (R : FrameRep (ZMod d) (PhaseSpace d)) :
    ∀ s, FrameRep (Sys.space (ZMod d) s) (Sys.space (PhaseSpace d) s)
  | .I => unitFrameRep
  | .S => R

theorem grossRepSys_F (R : FrameRep (ZMod d) (PhaseSpace d)) (hF : ∀ a, R.F a = phasePoint a)
    (s : Sys) : (grossRepSys R s).F = grossFrame s := by
  cases s
  · rfl
  · funext a; exact hF a

theorem grossRepSys_nonneg (hd : Odd d) (R : FrameRep (ZMod d) (PhaseSpace d))
    (hD : ∀ a, R.D a = (d : ℂ)⁻¹ • phasePoint a) (t : Sys)
    {M : Matrix (Sys.space (ZMod d) t) (Sys.space (ZMod d) t) ℂ} (hM : InCone (grossFrame t) M)
    (l' : Sys.space (PhaseSpace d) t) : 0 ≤ ((grossRepSys R t).D l' * M).trace.re := by
  cases t
  · obtain ⟨r, hr, h⟩ := inCone_unit hM
    show 0 ≤ ((1 : Matrix PUnit PUnit ℂ) * M).trace.re
    rw [Matrix.one_mul]
    simp [Matrix.trace, h, hr]
  · obtain ⟨r, hr, h⟩ := InCone.trace_phasePoint hd hM l'
    show 0 ≤ (R.D l' * M).trace.re
    rw [hD, Matrix.smul_mul, Matrix.trace_smul, h, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

end Existence

open Existence

/-- **Theorem 1(a), existence.** In odd dimension, Gross's representation is a nonnegative
quasiprobability representation of the stabilizer subtheory. (This direction is due to Gross;
the paper takes it as known.) -/
theorem gross_isNonneg (hd : Odd d) :
    ∃ R : FrameRep (ZMod d) (PhaseSpace d),
      (∀ a, R.F a = phasePoint a) ∧ R.IsNonneg (quditStabilizer d) := by
  obtain ⟨R, hF, hD⟩ := exists_grossRep hd
  refine ⟨R, hF, ⟨fun ρ hρ l => ?_, fun E hE l => ?_, fun Φ hΦ l' l => ?_⟩⟩
  · have key := stabProc_inCone hd hρ PUnit.unit
    have := grossRepSys_nonneg hd R hD .S key l
    change 0 ≤ (R.D l * ((1 : Matrix PUnit PUnit ℂ).trace • ρ)).trace.re at this
    rwa [trace_one_punit, one_smul] at this
  · have key := stabProc_inCone hd hE l
    have := grossRepSys_nonneg hd R hD .I key PUnit.unit
    change 0 ≤ ((1 : Matrix PUnit PUnit ℂ) * ((E * phasePoint l).trace • 1)).trace.re at this
    simp only [Matrix.one_mul, Matrix.trace_smul, trace_one_punit, smul_eq_mul, mul_one] at this
    simp only [Frame.effectRep, hF, Matrix.trace_mul_comm (phasePoint l)]
    exact this
  · have key := stabProc_inCone hd hΦ l
    have := grossRepSys_nonneg hd R hD .S key l'
    simpa [Frame.transRep, grossRepSys, grossFrame, hF] using this

/-- **Theorem 1(a), existence.** In odd dimension, Gross's representation is a nonnegative and
diagram-preserving quasiprobability representation of the stabilizer subtheory, on the sample
space `ℤ_d × ℤ_d`. -/
theorem QuasiModel.exists_gross (hd : Odd d) :
    ∃ ξ : QuasiModel (quditStabilizerTheory d) (Sys.space (PhaseSpace d)), ξ.IsNonneg ∧
      ∃ R : ∀ s, FrameRep (Sys.space (ZMod d) s) (Sys.space (PhaseSpace d) s),
        ξ.IsFrameRep R ∧ ∀ a : PhaseSpace d, (R .S).F a = phasePoint a := by
  obtain ⟨R, hF, hD⟩ := exists_grossRep hd
  obtain ⟨ξ, hξ⟩ := QuasiModel.exists_of_frameRep (T := quditStabilizerTheory d)
    quditStabilizerTheory_isGPT ⟨(inferInstance : Unique PUnit)⟩ (grossRepSys R)
  refine ⟨ξ, fun s t f hf l' l => ?_, grossRepSys R, hξ, hF⟩
  rw [hξ hf l' l, grossRepSys_F R hF]
  exact grossRepSys_nonneg hd R hD t (stabProc_inCone hd hf l) l'

/-- **Theorem 1(a), multi-particle, existence.** In odd dimension, the `n`-qudit Gross
representation (the product of single-qudit Gross representations) is a nonnegative
quasiprobability representation of the `n`-qudit stabilizer subtheory. -/
theorem multi_gross_isNonneg (hd : Odd d) (n : ℕ) :
    ∃ R : FrameRep (ZMod d) (PhaseSpace d), (∀ a, R.F a = phasePoint a) ∧
      (Frame.pi fun _ : Fin n => R.toFrame).IsNonneg (multiStabilizer d n) := by
  sorry

/-- **Theorem 1(a), multi-particle, existence.** In odd dimension, Gross's representation is a
nonnegative and diagram-preserving quasiprobability representation of the multi-qudit
stabilizer subtheory. -/
theorem RegisterModel.exists_gross (hd : Odd d) :
    ∃ ξ : RegisterModel (multiStabilizerTheory d) (PhaseSpace d), ξ.IsNonneg ∧
      ∃ R : FrameRep (ZMod d) (PhaseSpace d), ξ.IsFrameRep R ∧ ∀ a, R.F a = phasePoint a := by
  sorry

end Stab
