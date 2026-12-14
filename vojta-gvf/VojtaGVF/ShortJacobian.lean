module

public import VojtaGVF.ShortBasis
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalDeterminant
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalCost
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.WitnessExistence

@[expose] public section
noncomputable section
open Filter Topology Module
open scoped Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

section FiniteDet
namespace VojtaGVF.Descent

variable {K I A : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
  {S : ℕ} {x : A → K} {V : I → A → K} {T : ℝ}

def tests (V : I → A → K) (q : I → A) : Matrix I I K :=
  Matrix.of fun i j => V i (q j)

private lemma residual (w : FinPlace K) {x y : K} {d : ℤ}
    (h : w.abv (w.resPrime.val * x - d * y) ≤ (w.resPrime.val : ℝ)⁻¹) :
    w.abv (x - y * ((w.resPrime.val : K)⁻¹ * d)) ≤ 1 := by
  have hp : (w.resPrime.val : K) ≠ 0 := Nat.cast_ne_zero.mpr w.resPrime.property.ne_zero
  rw [← mul_le_mul_iff_right₀ (w.abv.pos hp),mul_one,← map_mul,mul_sub,mul_left_comm _ y,
    ← mul_assoc (w.resPrime.val : K),mul_inv_cancel₀ hp,one_mul,mul_comm y,w.abv_resPrime]
  exact h

/-- At a good prime, the pole of the determinant is at most one p.
If every chosen logarithmic coordinate is a unit, strictness followed by
rounding in the *original* number field gives exactly the tame charge. -/
theorem det_finite (h : Admissible x S V T) (q : I → A) (hne : (tests V q).det ≠ 0)
    (w : FinPlace K) :
    Real.log (w.abv (tests V q).det) ≤ ram w.place + penalty w.place (x ∘ q) := by
  rcases le_or_gt w.resPrime.val S with hs|hs
  · have hi := (DlogIsometry.det_integral w.abv w.isNonarchimedean (tests V q)
      (fun i j => h.2.1 w hs i (q j))).1
    exact (Real.log_nonpos (w.abv.nonneg _) hi).trans
      (add_nonneg (ram_nonneg _) (penalty_nonneg _ _))
  obtain ⟨⟨c,hc⟩,ht⟩ := h.2.2
  have hp := w.abv.pos (Nat.cast_ne_zero.mpr w.resPrime.property.ne_zero)
  have hp' : w.abv (w.resPrime.val : K) < 1 := by
    rw [w.abv_resPrime]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast w.resPrime.property.one_lt)
  have hm := DlogIsometry.det_rank_one w.abv w.isNonarchimedean (tests V q)
    (fun i => (c i (prime w) : K)) (fun j => Tame.value w (x (q j))) _ hp hp'
    (fun _ => w.isNonarchimedean.apply_intCast_le_one (map_zero_le _ 1) (map_one _) (map_neg_eq_map _))
    (fun j => Tame.integral w _) (fun i j => residual w (hc w hs i (q j)).2)
  rw [w.abv_resPrime,inv_inv] at hm
  by_cases hu : ∀ j, w.place.abv ((x ∘ q) j) = 1
  · rw [penalty_of_unit hu,add_zero]
    apply round_ram (v := w.place)
    refine Real.log_lt_log (w.abv.pos hne) (hm.2 fun j => ?_)
    have hj := Tame.reduction w (ht w hs) (x (q j))
    rwa [ord_unit (show w.abv (x (q j)) = 1 from hu j),Int.cast_zero,sub_zero,
      map_mul,e_unit _ (ht w hs),one_mul] at hj
  · rw [penalty_of_nonunit hu,ram_add_step]
    exact Real.log_le_log (w.abv.pos hne) hm.1

end VojtaGVF.Descent

end FiniteDet

section InfiniteDet
namespace VojtaGVF.Descent

variable {K I A : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
  {S : ℕ} {x : A → K} {V : I → A → K} {T : ℝ}

/-- Error at infinity. It occurs once after taking the weighted sum. -/
def overhead (d : ℕ) (T : ℝ) := Real.log d.factorial + d * T

omit [NumberField K] in
private lemma sign (v : NumberField.InfinitePlace K) (s : ℤˣ) : v.val ((s : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or s with rfl|rfl <;> simp

theorem det_infinite (h : Admissible x S V T) (q : I → A) (hne : (tests V q).det ≠ 0)
    (v : NumberField.InfinitePlace K) :
    Real.log (v (tests V q).det) ≤ overhead (Fintype.card I) T := by
  let d := Fintype.card I
  have ht : v (tests V q).det ≤ (d.factorial : ℝ) * (Real.exp T) ^ d := by
    rw [Matrix.det_apply',← nsmul_eq_mul,← Fintype.card_perm (α := I),← Finset.card_univ]
    refine (v.val.sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_)
    rw [map_mul,sign v,one_mul,map_prod]
    rw [show (Real.exp T)^d = ∏ _ : I, Real.exp T from by simp [d]]
    exact Finset.prod_le_prod₀ (fun _ _ => v.val.nonneg _) (fun i _ => h.1 v (σ i) (q i))
  refine (Real.log_le_log (v.val.pos hne) ht).trans_eq ?_
  rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (pow_ne_zero _ (Real.exp_pos _).ne'),Real.log_pow,Real.log_exp]
  rfl

end VojtaGVF.Descent

end InfiniteDet

section SumDet
namespace VojtaGVF.Descent

variable {K I A : Type} [Field K] [NumberField K] [Fintype I]

private def errorAt (c : ℝ) : Place K → ℝ
  | .inf _ => c
  | .fin _ => 0

private lemma error_support (c : ℝ) : Function.HasFiniteSupport
    (fun v : Place K => v.weight * errorAt c v) := by
  apply eventually_cofinite.mp
  exact Place.eventually_iff_fin.mpr (.of_forall fun _ => mul_zero _)

private lemma error_sum (c : ℝ) :
    (∑ᶠ v : Place K, v.weight * errorAt c v) = c := by
  rw [Place.finsum_split (error_support c)]
  simp [errorAt,← Finset.sum_mul,Place.sum_weight_inf]

variable [Finite A]

/-- The common factor Δ disappears by the product formula. This keeps
the coefficient of the tame different equal to one. -/
theorem sum_det {Δ : K} (hd : Δ ≠ 0) (f : A → I → K) (J : A → K)
    (hf : ∀ a j, f a j ≠ 0) (hn : ∀ a, J a ≠ 0) (c : ℝ)
    (hf' : ∀ (a : A) (w : FinPlace K),
      Real.log (w.abv (Δ * J a)) ≤ ram w.place + penalty w.place (f a))
    (hi : ∀ (a : A) (w : NumberField.InfinitePlace K), Real.log (w (Δ * J a)) ≤ c)
    (sel : Place K → A) :
    income f J sel ≤ (∑ᶠ v : Place K, v.weight * ram v) + c := by
  have h₁ : Function.HasFiniteSupport (fun v : Place K => v.weight *
      (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))) :=
    ((finiteSupport_log J sel).sub (finiteSupport_penalty hf sel)).mul_right _
  have h₂ : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abv Δ)) :=
    (Place.hasFiniteSupport_log Δ).mul_right _
  have h₃ : Function.HasFiniteSupport (fun v : Place K => v.weight * ram v) :=
    finiteSupport_ram.mul_right _
  rw [income,← zero_add (∑ᶠ v : Place K, v.weight * (Real.log _ - _)),
    ← Place.product_formula Δ,← finsum_add_distrib h₂ h₁,← error_sum (K := K) c,
    ← finsum_add_distrib h₃ (error_support _)]
  refine finsum_le_finsum (h₂.add h₁) (h₃.add (error_support _)) fun v => ?_
  simp only [← mul_add,← add_sub_assoc,← Real.log_mul (v.abv.pos hd).ne'
    (v.abv.pos (hn (sel v))).ne',← map_mul]
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) v.weight_pos.le
  cases v with
  | fin w => rw [errorAt,add_zero]; exact hf' _ w
  | inf w => exact (hi _ w).trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (ram_nonneg _)) (penalty_nonneg _ _))

end VojtaGVF.Descent

end SumDet

section StageDet
namespace VojtaGVF.Descent

variable {K I A : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]

variable (b : Basis I K (I → K)) (L : A × I → I → K)

def localJac (L : A × I → I → K) (a : A) : Matrix I I K :=
  Matrix.of fun d j => L (a,j) d

omit [NumberField K] in
lemma factor (a : A) :
    (tests (fun i t => L t ⬝ᵥ b i) (fun j => (a,j))).det =
      (Pi.basisFun K I).det b * (localJac L a).det := by
  have e : tests (fun i t => L t ⬝ᵥ b i) (fun j => (a,j)) =
      ((Pi.basisFun K I).toMatrix b)ᵀ * localJac L a := by
    ext i j
    simp [tests,localJac,Matrix.mul_apply,Basis.toMatrix_apply,dotProduct,mul_comm]
  rw [e,Matrix.det_mul,Matrix.det_transpose,Basis.det_apply]

/-- One finite-stage estimate, uniform in the choice of chart at each
place. No residue symbol, auxiliary normal closure or height error is
needed on its right hand side, apart from the archimedean overhead. -/
theorem stage_jacobian [Finite A] {S : ℕ} {T : ℝ} (f : A → I → K) (J : A → K)
    (hf : ∀ a j, f a j ≠ 0) (hn : ∀ a, J a ≠ 0) (hJ : ∀ a, J a = (localJac L a).det)
    (h : Admissible (fun t => f t.1 t.2) S (fun i t => L t ⬝ᵥ b i) T)
    (sel : Place K → A) :
    income f J sel ≤ (∑ᶠ v : Place K, v.weight * ram v) + overhead (Fintype.card I) T := by
  have hd := ((Pi.basisFun K I).isUnit_det b).ne_zero
  have he (a) := (factor b L a).trans (congrArg ((Pi.basisFun K I).det b * ·) (hJ a).symm)
  have hn' a := (he a).trans_ne (mul_ne_zero hd (hn a))
  refine sum_det hd f J hf hn _ (fun a w => ?_) (fun a w => ?_) sel
  · rw [← he a]
    exact det_finite h (fun j => (a,j)) (hn' a) w
  · rw [← he a]
    exact det_infinite h (fun j => (a,j)) (hn' a) w

end VojtaGVF.Descent

end StageDet

section ShortJacobian
namespace VojtaGVF.Descent

variable {ι K I A : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
  {F : ι → Type} [∀ n, Field (F n)] [∀ n, NumberField (F n)]
  {u : Ultrafilter ι} {H : ι → ℝ} {eval : K → ∀ n, F n}
  (he : IsEval u eval)

omit [∀ n, NumberField (F n)] [CharZero K] in
include he in
lemma det_eval (M : Matrix I I K) :
    ∀ᶠ n in u, eval M.det n = (M.map (fun x => eval x n)).det := by
  have eq : (fun n => (M.map (fun x => eval x n)).det) = (M.map eval).det := by
    funext n
    exact ((Pi.evalRingHom F n).map_det (M.map eval)).symm
  refine (Ultrafield.mk_eq_mk (u := u) (x := eval M.det)
    (y := fun n => (M.map (fun x => eval x n)).det)).mp ?_
  rw [eq, RingHom.map_det]
  exact (ultrahom he).map_det M

include he
variable [Algebra.EssFiniteType ℚ K] [Fintype A]

/-- Simultaneous tame bound, with a single o(H) and no hypothesis
on discriminant growth. This version also applies to ramified fields. -/
theorem tame_jacobian (hd : ∃ r, ∀ n, finrank ℚ (F n) ≤ r) (hh : Tendsto H u atTop)
    (hb : ∀ x : K, ∃ C, ∀ᶠ n in u, height (eval x n) ≤ C * H n)
    (b : Basis I K Ω[K⁄ℚ]) (f : A → I → K) (hf : ∀ a j, f a j ≠ 0) (J : A → K)
    (hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j))) (hn : ∀ a, J a ≠ 0) :
    ∃ E : ι → ℝ, Tendsto (fun n => E n / H n) u (𝓝 0) ∧
      ∀ᶠ n in u, ∀ sel : Place (F n) → A,
        income (fun a j => eval (f a j) n) (fun a => eval (J a) n) sel ≤
          (∑ᶠ v : Place (F n), v.weight * ram v) + E n := by
  obtain ⟨r,hr⟩ := hd
  let g : K →+* Global.L F hh :=
    (ultrahom he).codRestrict _ (fun x => Ultrafield.mk_mem_bddHeight.mpr (hb x))
  let y (p : A × I) := f p.1 p.2
  let Z (n : ι) (p : A × I) := eval (y p) n
  let L (n : ι) (p : A × I) (d : I) := eval (b.coord d (dlog ℚ (y p))) n
  obtain ⟨S,_,T,v,hv,hT⟩ := short_basis hh hr b y Z L g (fun _ => rfl) (fun _ _ => rfl) 0
  let d := Fintype.card I
  refine ⟨fun n => overhead d (T n),?_,?_⟩
  · simpa only [overhead,add_div,mul_div_assoc,mul_zero,add_zero] using
      ((tendsto_const_nhds (x := Real.log d.factorial)).div_atTop hh).add (hT.const_mul (d : ℝ))
  have nz (x : K) (hx : x ≠ 0) : ∀ᶠ n in u, eval x n ≠ 0 :=
    Ultrafield.mk_ne_zero.mp ((map_ne_zero (ultrahom he)).mpr hx)
  have hj (a) : ∀ᶠ n in u, eval (J a) n = (localJac (L n) a).det := by
    rw [hJ,Basis.det_apply]
    exact det_eval he _
  filter_upwards [hv,eventually_all.mpr hj,eventually_all.mpr fun a => nz _ (hn a),
    eventually_all.mpr fun a => eventually_all.mpr fun j => nz _ (hf a j)] with n hv hj hn hf
  exact stage_jacobian (v n) (L n) _ _ hf hn hj hv.2

end VojtaGVF.Descent

namespace VojtaGVF

/-- §9 via the descended logarithmic basis. -/
theorem shortJacobian : BoundedDegreeJacobianBound := by
  intro ι K F _ _ _ _ _ u eval he hd H hh hb I _ _ b A _ _ f hf J hJ hn ε hp
  obtain ⟨E,hE,hb⟩ := Descent.tame_jacobian he hd hh hb b f hf J hJ hn
  filter_upwards [hb,hE.eventually (gt_mem_nhds hp),hh.eventually (eventually_gt_atTop 0)]
    with n hn hε h₀ sel
  exact (hn sel).trans (add_le_add ram_sum_le ((div_lt_iff₀ h₀).mp hε).le)

end VojtaGVF

end ShortJacobian
