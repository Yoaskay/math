module

public import VojtaGVF.Realization
public import OAI.NumberTheory.Transcendence.Geo.Wedge.Basic
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.TangentExtension
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalDeterminant
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry

@[expose] public section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Stage
open Filter Module Projective
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
variable {I K : Type} [Field K]

lemma upper [Finite I] (f : AbsoluteValue K ℝ) (x : I → K) (i : I) : f (x i) ≤ normMax f x :=
  le_ciSup (Set.finite_range (fun j => f (x j))).bddAbove i

lemma log_finite [Fintype I] [NumberField K] (a : I → K) : ∀ᶠ w : Place K in cofinite, logMax w.abv a = 0 := by
  cases isEmpty_or_nonempty I
  · simp [logMax]
  filter_upwards [eventually_all.mpr (fun i =>
    eventually_cofinite.mpr (Place.hasFiniteSupport_log (a i)))] with w hw
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.abv (a i))
  rw [logMax,← hi]
  exact hw i

lemma arithmetic_step (w : Place ℚ) : step w = ArithmeticLimit.step w := by
  cases w with
  | inf w => rfl
  | fin w =>
    have hw : w.e = 1 := (mul_eq_one.mp (show w.deg = 1 from w.place.rat_deg)).1
    simp only [step,hw,Nat.cast_one,div_one]
    rfl

end VojtaGVF.Stage

namespace VojtaGVF.Cotangent

section Covector
open Module KaehlerDifferential
open OAI.NumberTheory.Transcendence
variable {r : ℕ} {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E] [Algebra K E]

abbrev Form (K : Type) [Field K] [CharZero K] (r : ℕ) := Wedge K r Ω[K⁄ℚ]
abbrev Tangent (E : Type) [Field E] [CharZero E] := Derivation ℚ E E

def change (K E : Type) [Field K] [Field E] [CharZero K] [CharZero E] [Algebra K E] :
    Ω[K⁄ℚ] →ₛₗ[algebraMap K E] Ω[E⁄ℚ] where
  toFun := KaehlerDifferential.map ℚ ℚ K E
  map_add' := map_add _
  map_smul' a w := by rw [map_smul,IsScalarTower.algebraMap_smul E]

def dual (E : Type) [Field E] [CharZero E] :=
  (linearMapEquivDerivation ℚ E (M := E)).symm

lemma eval_log (d : Tangent E) (x : E) : dual E d (dlog ℚ x) = d x / x := by
  change d.liftKaehlerDifferential (x⁻¹ • D ℚ E x) = _
  rw [map_smul,smul_eq_mul,Derivation.liftKaehlerDifferential_comp_D,div_eq_inv_mul]

def test (d : Fin r → Tangent E) : Form K r →ₛₗ[algebraMap K E] E :=
  Wedge.liftComp (change K E)
    (Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun i => dual E (d i)))

lemma evaluate (d : Fin r → Tangent E) (w : Fin r → Ω[K⁄ℚ]) :
    test d (Wedge.wedge K r w) = (Matrix.of fun i j => dual E (d i) (change K E (w j))).det := by
  rw [test,Wedge.liftComp_wedge,← Matrix.det_transpose]
  rfl

def tensor (E : Type) [Field E] [CharZero E] [Algebra K E] (w : Fin r → Ω[K⁄ℚ]) :
    MultilinearMap E (fun _ : Fin r => Tangent E) E :=
  Matrix.detRowAlternating.toMultilinearMap.compLinearMap (fun _ =>
    (LinearMap.pi fun j => LinearMap.applyₗ (change K E (w j))).comp (dual E).toLinearMap)

lemma tensor_apply (d : Fin r → Tangent E) (w : Fin r → Ω[K⁄ℚ]) :
    tensor E w d = test d (Wedge.wedge K r w) := (evaluate d w).symm

/-- A nonzero decomposable exterior form remains a nonzero tangent
tensor even after adjoining the marker. -/
theorem tensor_ne (E : Type) [Field E] [CharZero E] [Algebra K E] {w : Fin r → Ω[K⁄ℚ]}
    (hw : LinearIndependent K w) : tensor E w ≠ 0 := by
  obtain ⟨g,hg⟩ := hw.repr.exists_extend
  choose f hf using fun i : Fin r => exists_extend_dual E
    ((Algebra.linearMap K E).comp ((Finsupp.lapply i).comp g))
  let d i := (dual E).symm (f i)
  have he : Matrix.of (fun i j => dual E (d i) (change K E (w j))) = 1 := by
    ext i j
    rw [Matrix.of_apply,show dual E (d i) = f i from (dual E).apply_symm_apply _]
    change f i (KaehlerDifferential.map ℚ ℚ K E (w j)) = _
    rw [hf]
    let v : Submodule.span K (Set.range w) := ⟨w j,Submodule.subset_span (Set.mem_range_self _)⟩
    have eg : g (w j) = Finsupp.single j 1 :=
      (LinearMap.congr_fun hg v).trans (hw.repr_eq_single j v rfl)
    simp [eg,Matrix.one_apply,Finsupp.single_apply,eq_comm]
  intro h
  have h0 : tensor E w d = 0 := by rw [h]; rfl
  rw [tensor_apply,evaluate,he,Matrix.det_one] at h0
  exact one_ne_zero h0

end Covector

/-!
Adjoin one bounded-height rational sequence, the squarefree marker of
the two families used to count the boundary. At a charged place this
pins the ambient step inside the auxiliary field of finite type.
-/
section Marker
open Filter Topology Module
open scoped ENNReal
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Adelic Sequences Joint

variable {ι I K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] [Fintype I]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}

local notation "R" => Global.L (Rational ι) hh

lemma marker (x : I → R) :
    ∃ (t : R) (r : ι → ℕ), Ultrafield.mk (fun n => (r n : ℚ)) = t.val ∧
      ∀ n, Marks (r n) (fun j => (x j).val.rep n) := by
  choose r _ hm hr using fun n => exists_marker (fun j => (x j).val.rep n)
  choose c hc using fun j => Ultrafield.mem_bddHeight.mp (x j).property
  have ht : Ultrafield.mk (u := u) (fun n => (r n : ℚ)) ∈ Ultrafield.bddHeight hh := by
    refine Ultrafield.mk_mem_bddHeight.mpr ⟨2 * ∑ j, c j,?_⟩
    filter_upwards [eventually_all.mpr hc] with n hn
    refine (hr n).trans ?_
    rw [Module.finrank_self,Nat.cast_one,one_mul,mul_assoc,Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hn j) (by norm_num)
  exact ⟨⟨_,ht⟩,r,rfl,hm⟩

/-- Prescribe an extra finite set (for instance the coefficients of
a moving covector) in addition to the squarefree marker. -/
theorem enlarge_with [Algebra.EssFiniteType ℚ K] (ψ : K →+* R) (x : I → K)
    (s : Set R) (hs : s.Finite) :
    ∃ B : IntermediateField ℚ R, Algebra.EssFiniteType ℚ B ∧ s ⊆ B ∧
      ∃ θ : K →+* B, (∀ y, B.val (θ y) = ψ y) ∧
        ∃ (t : B) (r : ι → ℕ), Ultrafield.mk (fun n => (r n : ℚ)) = t.val.val ∧
          ∀ n, Marks (r n) (fun j => (ψ (x j)).val.rep n) := by
  obtain ⟨m,r,hr,hm⟩ := marker (ψ ∘ x)
  let := ψ.toAlgebra
  let B := IntermediateField.adjoin K (insert m s)
  have : Algebra.EssFiniteType K B :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (hs.insert _))
  refine ⟨B.restrictScalars ℚ,Algebra.EssFiniteType.comp ℚ K B,?_,algebraMap K B,
    fun _ => rfl,⟨m,?_⟩,r,hr,hm⟩
  · intro y hy
    exact IntermediateField.subset_adjoin K (insert m s) (Set.mem_insert_of_mem _ hy)
  · exact IntermediateField.subset_adjoin K (insert m s) (Set.mem_insert _ _)

theorem enlarge [Algebra.EssFiniteType ℚ K] (ψ : K →+* R) (x : I → K) :
    ∃ B : IntermediateField ℚ R, Algebra.EssFiniteType ℚ B ∧
      ∃ θ : K →+* B, (∀ y, B.val (θ y) = ψ y) ∧
        ∃ (t : B) (r : ι → ℕ), Ultrafield.mk (fun n => (r n : ℚ)) = t.val.val ∧
          ∀ n, Marks (r n) (fun j => (ψ (x j)).val.rep n) := by
  obtain ⟨B,hB,_,h⟩ := enlarge_with ψ x ∅ Set.finite_empty
  exact ⟨B,hB,h⟩

variable {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ) (v : A.V)

omit [CharZero E] in
lemma rationalImage (φ : E →+* Q u) : ArithmeticLimit.RationalImage u φ (RingHom.id E) := by
  intro x
  exact ⟨(φ x).rep, by simp⟩

omit [CharZero E] in
lemma price_eq (hv : 0 < A.τ v) : (gap A v).toReal = A.τ v := by
  have he : gap A v = ENNReal.ofReal (A.τ v) := by
    apply tendsto_nhds_unique (gap_limit A v)
    refine (ENNReal.tendsto_ofReal (A.step_lim hv)).congr fun z => ?_
    rw [Stage.arithmetic_step]
  rw [he,ENNReal.toReal_ofReal hv.le]

/-- Whenever any of the prescribed entries is a nonunit, the auxiliary
element t realizes the step. -/
def Pins (t : E) (x : I → E) : Prop :=
  ∀ v, 0 < A.τ v → ∀ i, x i ≠ 0 → A.G.abs v (x i) ≠ 1 →
    A.G.abs v t = Real.exp (- A.τ v)

omit [CharZero E] [Fintype I] in
theorem pins {t : E} {x : I → E} {r : ι → ℕ} {X : I → ι → ℚ}
    (ht : Ultrafield.mk (fun n => (r n : ℚ)) = φ t)
    (hx : ∀ j, Ultrafield.mk (X j) = φ (x j))
    (hm : ∀ n, Marks (r n) (fun j => X j n)) : Pins A t x := by
  intro v hv i hi hu
  have he : Real.log (A.G.abs v t) = -A.τ v := by
    refine tendsto_nhds_unique (A.val_lim v ht) ((A.step_lim hv).neg.congr' ?_)
    filter_upwards [A.eventual_fin hv, A.eventual_pos v (hx i) hi,
      A.eventual_nonunit v (hx i) hu]
    rintro ⟨n,w⟩ hw hp he
    cases w with
    | inf w => exact (hw rfl).elim
    | fin w =>
      rcases hm n w with h|h
      · exact (he (h.2 i ((map_ne_zero _).mp hp.ne'))).elim
      · rw [Place.abv_fin,h,Real.log_inv,neg_div]
        rfl
  have hpos : 0 < A.G.abs v t := by
    apply lt_of_le_of_ne ((A.G.abs v).nonneg _)
    intro h
    rw [← h,Real.log_zero] at he
    exact (neg_neg_of_pos hv).ne he.symm
  rw [← he,Real.exp_log hpos]

omit [CharZero E] in
lemma logMax_one {a : I → E} (ha : a ≠ 0) (hu : ∀ i, a i ≠ 0 → A.G.abs v (a i) = 1) :
    logMax (A.G.abs v) a = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have : Nonempty I := ⟨i⟩
  refine Eq.trans (congrArg Real.log (le_antisymm (ciSup_le fun j => ?_)
    ((hu i hi).symm.trans_le (le_ciSup (Set.finite_range (fun j => A.G.abs v (a j))).bddAbove i)))) Real.log_one
  by_cases hj : a j = 0
  · rw [hj,map_zero]
    exact zero_le_one
  exact (hu j hj).le

omit [CharZero E] in
theorem Pins.contact {J : Type} [Fintype J] {a : I → E} {b : J → E} {t : E}
    (h : Pins A t (Sum.elim a b)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : 0 < A.τ v) (hl : 0 < logMax (A.G.abs v) a - logMax (A.G.abs v) b) :
    A.G.abs v t = Real.exp (- A.τ v) := by
  by_contra he
  have h₁ := logMax_one A v ha fun i hi => Classical.byContradiction fun hn => he (h v hv (.inl i) hi hn)
  have h₂ := logMax_one A v hb fun i hi => Classical.byContradiction fun hn => he (h v hv (.inr i) hi hn)
  simp [h₁,h₂] at hl

omit [CharZero E] in
lemma powers {t : E} (hv : 0 < A.τ v) (he : A.G.abs v t = Real.exp (- A.τ v))
    (x : E) (hx : x ≠ 0) : ∃ n : ℤ, A.G.abs v x = A.G.abs v t ^ n := by
  obtain ⟨n, hn⟩ := A.ticks_rational (rationalImage φ) v x hv
  refine ⟨-n, ?_⟩
  rw [he]
  apply Real.log_injOn_pos ((A.G.abs v).pos hx) (zpow_pos (Real.exp_pos _) _)
  rw [Real.log_zpow, Real.log_exp, Int.cast_neg,neg_mul_neg]
  exact hn

end Marker

section LocalWedge
open Filter Topology Module KaehlerDifferential
open OAI.NumberTheory.Transcendence
open Adelic Sequences Joint

variable {ι K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] [Algebra K E]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ)
  (v : A.V) {r : ℕ}

local notation "N" => A.G.abs v

def Ball (d : Tangent E) : Prop :=
  ∀ x, (A.τ v = 0 ∨ N x = 1) → N (d x / x) ≤ 1

lemma rational_le (q : ℚ) : N (algebraMap ℚ E q) ≤ 1 := by
  change N (q : E) ≤ 1
  rw [Rat.cast_def,map_div₀,A.trivial_nat _ _ q.den_ne_zero,div_one]
  exact (A.G.nonarch v).apply_intCast_le_one (map_zero_le _ 1) (map_one _) (map_neg_eq_map _)

lemma regular {d : Tangent E} (hd : Ball A v d) (x : E) (hx : N x ≤ 1) :
    N (dual E d (D ℚ E x)) ≤ 1 := by
  change N (d.liftKaehlerDifferential (D ℚ E x)) ≤ _
  rw [Derivation.liftKaehlerDifferential_comp_D]
  have unit y (hy : N y = 1) : N (d y) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀,hy,div_one] at h
  rcases hx.eq_or_lt with h|h
  · exact unit x h
  have e : N (x + 1) = 1 := by
    rw [(A.G.nonarch v).add_eq_right_of_lt (map_neg_eq_map _) (by rwa [map_one]),map_one]
  simpa only [map_add,d.map_one_eq_zero,add_zero] using unit _ e

/-- The cost is paid once per determinant, independently of its rank
and the number of nonunit factors. -/
theorem wedge_le {d : Fin r → Tangent E} (hd : ∀ i, Ball A v (d i))
    (x : Fin r → K) {q : ℝ} (hq : 0 ≤ q) {t : E}
    (paid : 0 < A.τ v → (¬ ∀ i, N (algebraMap K E (x i)) = 1) →
      N t = Real.exp (-A.τ v) ∧ A.τ v ≤ q) :
    N (test d (Wedge.wedge K r (fun i => dlog ℚ (x i)))) ≤ Real.exp q := by
  have e : ∀ a : K, change K E (dlog ℚ a) = dlog ℚ (algebraMap K E a) :=
    fun a => map_dlog ℚ E a
  rw [evaluate]
  simp_rw [e]
  by_cases hu : A.τ v = 0 ∨ ∀ i, N (algebraMap K E (x i)) = 1
  · refine (DlogIsometry.det_integral _ (A.G.nonarch v) _ (fun i j => ?_)).1.trans
      (Real.one_le_exp hq)
    rw [Matrix.of_apply,eval_log]
    exact hd i _ (hu.imp_right fun h => h j)
  obtain ⟨ht,hn⟩ := not_or.mp hu
  have hp := lt_of_le_of_ne (A.τ_nonneg v) (Ne.symm ht)
  obtain ⟨he,hl⟩ := paid hp hn
  have hpos : 0 < N t := he.symm ▸ Real.exp_pos _
  have hlt : N t < 1 := he.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp))
  have h := (DlogIsometry.det_discrete _ (A.G.nonarch v) E dlogIsometry (rational_le A v)
    t hpos hlt (powers A v hp he) (fun i => dual E (d i))
    (fun i => regular A v (hd i)) (fun i => algebraMap K E (x i))).1
  refine h.trans ?_
  change (N t)⁻¹ ≤ _
  rw [he,Real.exp_neg,inv_inv]
  exact Real.exp_le_exp.mpr hl

lemma span_bound {P : Subring K}
    (hp : ∀ x ∈ P, N (algebraMap K E x) ≤ 1)
    {s : Set (Form K r)} {q : ℝ} {d : Fin r → Tangent E}
    (h : ∀ x ∈ s, N (test d x) ≤ Real.exp q)
    {w : Form K r} (hw : w ∈ Submodule.span P s) : N (test d w) ≤ Real.exp q := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero,map_zero]; exact (Real.exp_pos q).le
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (A.G.nonarch v _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    change N (test d ((a : K) • x)) ≤ _
    rw [LinearMap.map_smulₛₗ,smul_eq_mul,map_mul]
    exact (mul_le_of_le_one_left ((A.G.abs v).nonneg _) (hp _ a.property)).trans hx

end LocalWedge

end VojtaGVF.Cotangent
