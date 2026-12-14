module

public import VojtaGVF.Marked
public import VojtaGVF.Window
public import VojtaGVF.Realization
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

section Primes
open Filter Topology MeasureTheory
open scoped Classical
namespace VojtaGVF.Marked
open Sequences Adelic Distribution

variable {ι I : Type} {J : I → Type} [Fintype I] [Nonempty I]
  [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
  {u : Ultrafilter ι} {H : ι → ℝ}
  {m : Marks ℚ J} {x : I → ℚ} {P : ι → Marks ℚ J} {X : ι → I → ℚ}

lemma vp_lt (p : Nat.Primes) (a : ℤ) : vp p a < 1 ↔ (p.val : ℤ) ∣ a := by
  let v := primeEquiv.symm p
  have he : v.resPrime = p := primeEquiv.apply_symm_apply _
  have h := (v.abv_lt_one_iff (a : NumberField.RingOfIntegers ℚ)).trans (v.intCast_mem a)
  rw [he] at h
  simpa [vp,v] using h

lemma vp_primitive (p : Nat.Primes) {a b : ℤ} (hc : IsCoprime a b) :
    max (vp p a) (vp p b) = 1 := by
  have le (z : ℤ) : vp p z ≤ 1 := by
    simpa [vp] using (primeEquiv.symm p).abv_le_one (z : NumberField.RingOfIntegers ℚ)
  refine (max_le (le _) (le _)).eq_or_lt.resolve_right fun h => ?_
  have hp : Prime (p.val : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using p.property)
  exact hp.not_isUnit (hc.isUnit_of_dvd' ((vp_lt _ _).mp (max_lt_iff.mp h).1)
    ((vp_lt _ _).mp (max_lt_iff.mp h).2))

/-- In primitive coordinates the local test is ordinary divisibility.
The scalar t permits arbitrary rational representatives of the mark. -/
theorem incidence (p : Nat.Primes) {a b r s : ℤ} (hab : IsCoprime a b)
    (hrs : IsCoprime r s) (hs : s ≠ 0) {t : ℚ} (ht : t ≠ 0) :
    vp p (form (t*a,t*b) ((r:ℚ)/s)) <
      Projective.normMax (vp p) (coeff (t*a,t*b)) * max 1 (vp p ((r:ℚ)/s)) ↔
      (p.val : ℤ) ∣ a*r + b*s := by
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  have e : form (t*a,t*b) ((r:ℚ)/s) = t * ((a*r+b*s : ℤ) : ℚ) / s := by
    simp only [form,Algebra.algebraMap_self_apply,Int.cast_add,Int.cast_mul]
    field_simp
  have em : Projective.normMax (vp p) (coeff (t*a,t*b)) = vp p t := by
    have h : Projective.normMax (vp p) (coeff (t*a,t*b)) =
        max (vp p (t*a)) (vp p (t*b)) := by
      apply le_antisymm
      · apply ciSup_le
        rintro (_|_)
        · exact le_max_right ..
        · exact le_max_left ..
      · apply max_le
        · exact le_ciSup (Set.finite_range (fun i => vp p (coeff (t*a,t*b) i))).bddAbove true
        · exact le_ciSup (Set.finite_range (fun i => vp p (coeff (t*a,t*b) i))).bddAbove false
    rw [h,map_mul,map_mul,← mul_max_of_nonneg _ _ ((vp p).nonneg _),vp_primitive p hab,mul_one]
  have es := (vp p).pos hs'
  rw [e,em,map_div₀,map_div₀,map_mul,← vp_lt,← mul_lt_mul_iff_left₀ es,div_mul_cancel₀ _ es.ne',
    mul_assoc,max_mul_of_nonneg _ _ es.le,one_mul,div_mul_cancel₀ _ es.ne',max_comm,
    vp_primitive p hrs,mul_one]
  exact mul_lt_iff_lt_one_right ((vp p).pos ht)

omit [Nonempty I] [∀ i, Nonempty (J i)] in
theorem hits_finite (hr : Regular m x) : {w : Place ℚ | hits w.abv m x}.Finite := by
  suffices h : ∀ᶠ w : Place ℚ in cofinite, ¬hits w.abv m x by
    simpa [eventually_cofinite] using h
  have hf : ∀ᶠ w : Place ℚ in cofinite, ∀ i j, w.abv (form (m i j) (x i)) = 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => Place.eventually_one (hr i j)
  have ha : ∀ᶠ w : Place ℚ in cofinite, ∀ i j b, w.abv (coeff (m i j) b) ≤ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun b =>
      Place.eventually_le_one _
  filter_upwards [hf,ha,eventually_all.mpr (fun i => Place.eventually_le_one (x i))] with w hw h hx
  rintro ⟨i,j,hi⟩
  rw [hw,max_eq_left (hx i),mul_one] at hi
  exact hi.not_ge (ciSup_le (h i j))

omit [Nonempty I] [∀ i, Nonempty (J i)] in
theorem primes_finite (hr : Regular m x) : {p : Nat.Primes | hits (vp p) m x}.Finite :=
  (hits_finite hr).preimage (f := Place.fin ∘ primeEquiv.symm)
    (Place.fin_injective.comp primeEquiv.symm.injective).injOn

omit [Nonempty I] [∀ i, Nonempty (J i)] in
theorem finite_step (hr : Regular m x) :
    Function.HasFiniteSupport (fun w : Place ℚ => if hits w.abv m x then step w else 0) :=
  (hits_finite hr).subset fun w hw => by
    by_contra hn
    exact hw (ite_eq_right hn)

omit [Nonempty I] [∀ i, Nonempty (J i)] in
/-- No infinite-support convention for finsum is used. Each rational prime
appears once, even if several coordinates reduce to the boundary. -/
theorem radical_eq (hr : Regular m x) :
    radical m x = ∑ p ∈ (primes_finite hr).toFinset, Real.log (p.val : ℝ) := by
  have hf : Function.HasFiniteSupport (fun w : Place ℚ => w.weight *
      (if hits w.abv m x then step w else 0)) := (finite_step hr).mul_right _
  rw [radical, Place.finsum_split hf]
  have hu : (∑ w : NumberField.InfinitePlace ℚ, (Place.inf w).weight *
      (if hits (Place.inf w).abv m x then step (Place.inf w) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    split_ifs <;> simp only [step,mul_zero]
  rw [hu, zero_add]
  let f (p : Nat.Primes) := if hits (vp p) m x then Real.log (p.val : ℝ) else 0
  have he (w : FinPlace ℚ) : (Place.fin w).weight *
      (if hits (Place.fin w).abv m x then step (Place.fin w) else 0) = f (primeEquiv w) := by
    have hw : w.e = 1 := (mul_eq_one.mp (show w.deg = 1 from w.place.rat_deg)).1
    simp [f,vp,step,hw]
    rfl
  simp_rw [he]
  rw [finsum_comp_equiv primeEquiv, finsum_eq_sum_of_support_subset f
    (s := (primes_finite hr).toFinset) (by
      intro p hp
      rw [Set.Finite.coe_toFinset]
      by_contra hn
      exact hp (ite_eq_right hn))]
  exact Finset.sum_congr rfl fun p hp => ite_eq_left ((primes_finite hr).mem_toFinset.mp hp)

abbrev RatSite (ι : Type) := Site (fun _ : ι => ℚ)

def rowSet (P : ι → Marks ℚ J) (X : ι → I → ℚ) (i : I) : Set (RatSite ι) :=
  {z | 0 < step z.2 ∧ ∃ j, z.2.abv (form (P z.1 i j) (X z.1 i)) <
    Projective.normMax z.2.abv (coeff (P z.1 i j)) * max 1 (z.2.abv (X z.1 i))}

def contactStep (P : ι → Marks ℚ J) (X : ι → I → ℚ) (z : RatSite ι) : ℝ :=
  if Regular (P z.1) (X z.1) ∧ hits z.2.abv (P z.1) (X z.1) then step z.2 else 0

omit [Nonempty I] [∀ i, Nonempty (J i)] in
/-- Theorem 3.1 on the fibre. The window is exactly the union of contacts
on the regular stages. Outside those stages we give it zero weight. -/
theorem JointBound.window (h : JointBound u H P X) (hh : Tendsto H u atTop) :
    ∃ W : Window u H (weight (F := fun _ => ℚ)), W.d = contactStep P X ∧
    ∃ a : I → ℝ, (∀ i, Tendsto (fun n => height (X n i) / H n) u (𝓝 (a i))) ∧
      let t := (W.mass hh (fun z => z.2.weight_pos)).μ.real (⋃ i, patch u (rowSet P X i))
      Tendsto (fun n => radical (P n) (X n) / H n) u (𝓝 t) ∧ weighted J a ≤ t := by
  obtain ⟨hr,a,r,ha,ht,hw⟩ := h
  let d := contactStep P X
  have hn (z : RatSite ι) : 0 ≤ d z := by
    unfold d contactStep
    split
    · exact step_nonneg _
    · exact le_rfl
  have hf (i) : Function.HasFiniteSupport (fun w : Place ℚ => d ⟨i,w⟩) := by
    by_cases hi : Regular (P i) (X i)
    · simpa only [d,contactStep,hi,true_and] using finite_step hi
    · simp [d,contactStep,hi,Function.HasFiniteSupport,Function.support]
  have hsum (i) : Function.HasFiniteSupport
      (fun w : Place ℚ => weight (F := fun _ => ℚ) ⟨i,w⟩ * d ⟨i,w⟩) := (hf i).mul_right _
  have he (i) (hi : Regular (P i) (X i)) :
      (∑ᶠ w : Place ℚ, w.weight * d ⟨i,w⟩) = radical (P i) (X i) := by
    simp only [d,contactStep,radical,hi,true_and]
  have hb : Budget u H weight d := by
    refine finiteBudget hf hh ⟨r+1,?_⟩
    filter_upwards [hr,ht.eventually_lt_const (lt_add_one _),
        hh.eventually (eventually_gt_atTop 0)] with i hi hl hp
    simp only [abs_of_nonneg (hn _),he i hi]
    exact ((div_lt_iff₀ hp).mp hl).le
  let W : Window u H (weight (F := fun _ => ℚ)) :=
    ⟨d,hn,fun i => summable_of_hasFiniteSupport (hsum i),hb⟩
  let T := ⋃ i, rowSet P X i
  have hp : patch u T = ⋃ i, patch u (rowSet P X i) := by
    ext v
    simp only [patch,Set.mem_ofPred_eq,Set.mem_iUnion]
    change (∀ᶠ z in v.val, z ∈ T) ↔ _
    simp only [T,Set.mem_iUnion,Ultrafilter.eventually_exists_iff]
    rfl
  have hd : T.indicator W.d = d := by
    funext z
    by_cases hz : z ∈ T
    · exact Set.indicator_of_mem hz _
    rw [Set.indicator_of_notMem hz]
    dsimp only [d,contactStep]
    split
    · next h =>
      rcases h.2 with ⟨i,j,hj⟩
      exact (step_nonneg _).eq_or_lt.resolve_right (fun hs =>
        hz (Set.mem_iUnion.mpr ⟨i,hs,j,hj⟩))
    · rfl
  have hm := W.measure_limit hh (fun z => z.2.weight_pos) T
  rw [hp,hd] at hm
  have hlim := hm.congr' (f₂ := fun i => radical (P i) (X i) / H i) (by
    filter_upwards [hr] with i hi
    rw [tsum_eq_finsum (hsum i),← he i hi]
    rfl)
  exact ⟨W,rfl,a,ha,hlim,hw.trans_eq (tendsto_nhds_unique ht hlim)⟩

end VojtaGVF.Marked

end Primes

section Atom
open Filter Topology MeasureTheory
open scoped ENNReal
namespace VojtaGVF.Adelic.System
open Distribution

variable {ι E : Type} {F : ι → Type}
  [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}
  (A : System u H φ) (w : ∀ i, Place (F i))

/-- The weight of the graph times the logarithm at its limit point
recovers precisely the local, possibly unbounded, contribution. -/
theorem graph_log {x : E} {X : ∀ i, F i} (hX : Ultrafield.mk X = φ x) :
    let v := graphPoint u w
    Tendsto (fun i => (w i).weight * Real.log ((w i).abv (X i)) / H i) u
      (𝓝 (A.D.μ.real {v} * Real.log (A.abs v x))) := by
  intro v
  rw [A.log_abs]
  refine ((A.D.graph_mass w).mul ((A.log_limit v hX).comp (tendsto_graph u w))).congr fun i => ?_
  change (w i).weight * A.D.s (graph w i) / H i *
      (Real.log ((w i).abv (X i)) / A.D.s (graph w i)) = _
  rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ (A.D.pos _).ne']

/-- The step size is defined intrinsically on the full completed residue field. -/
def spacing (v : Fibre u F) : ℝ≥0∞ := gamma (A.residue v)

theorem spacing_limit (v : Fibre u F) :
    Tendsto (fun z : Site F => ENNReal.ofReal (step z.2 / A.D.s z)) v.val (𝓝 (A.spacing v)) :=
  Bounded.gamma_limit (Places.placeMesh (F := fun z : Site F => F z.1)
    (fun z => z.2) A.D.pos v.val (A.nat_limit v 2))

/-- At an atom of positive mass the normalized cost of one step is
expressible in terms of the ambient completed residue field alone. -/
theorem graph_gap {c : ℝ} (hp : 0 < A.D.μ.real {graphPoint u w})
    (h : Tendsto (fun i => (w i).weight * step (w i) / H i) u (𝓝 c)) :
    let v := graphPoint u w
    A.spacing v = ENNReal.ofReal (c / A.D.μ.real {v}) := by
  intro v
  have hg : Tendsto (fun i => ENNReal.ofReal (step (w i) / A.D.s (graph w i))) u
      (𝓝 (A.spacing v)) := (A.spacing_limit v).comp (tendsto_graph u w)
  apply tendsto_nhds_unique hg
  apply ENNReal.tendsto_ofReal
  refine (h.div (A.D.graph_mass w) hp.ne').congr' ?_
  filter_upwards [A.growth.eventually (eventually_gt_atTop 0)] with i hi
  change _ / ((w i).weight * _ / H i) = _
  rw [div_div_div_cancel_right₀ hi.ne', mul_div_mul_left _ _ (w i).weight_pos.ne']

def values (v : Fibre u F) : Set ℝ := VojtaGVF.logs (A.residue v)

theorem graph_dense (v : Fibre u F) (h : A.spacing v = 0) :
    A.values v = Set.univ :=
  (Places.placeMesh (F := fun z : Site F => F z.1) (fun z => z.2)
    A.D.pos v.val (A.nat_limit v 2)).dense h

theorem graph_discrete (v : Fibre u F) {d : ℝ} (h : A.spacing v = ENNReal.ofReal d)
    (hd : 0 < d) :
    A.values v = Set.range (fun n : ℤ => (n : ℝ) * d) := by
  have h₀ : A.spacing v ≠ 0 := h.trans_ne (ENNReal.ofReal_pos.mpr hd).ne'
  have h₁ : A.spacing v ≠ ∞ := h.trans_ne ENNReal.ofReal_ne_top
  have he : VojtaGVF.logs (A.residue v) = Set.range (fun n : ℤ => (n : ℝ) * (A.spacing v).toReal) :=
    (Places.placeMesh (F := fun z : Site F => F z.1) (fun z => z.2)
      A.D.pos v.val (A.nat_limit v 2)).discrete h₀ h₁
  rw [h,ENNReal.toReal_ofReal hd.le] at he
  exact he

end VojtaGVF.Adelic.System

end Atom

section MarkedSpace
open Filter Topology MeasureTheory IntermediateField
namespace VojtaGVF.Marked
open Sequences Adelic Distribution

variable {ι I E : Type} {J : I → Type} [Fintype I] [Nonempty I]
  [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {P : ι → Marks ℚ J} {X : ι → I → ℚ}
  [Field E] {φ : E →+* Q u}

abbrev RatFibre (u : Ultrafilter ι) := Fibre u (fun _ => ℚ)

def totalHeight (A : System u H φ) (J : I → Type) [∀ i, Fintype (J i)]
    (x : I → E) (v : RatFibre u) := weighted J (fun i => size (A.abs v) (x i))

def once (A : System u H φ) (m : Marks E J) (x : I → E) (v : RatFibre u) :=
  cutoff (unionLog (A.abs v) m x) (A.spacing v)

omit [∀ i, Nonempty (J i)] in
/-- At every spot the scaled step on the contact window converges to
the truncated contact computed in the ambient completed residue field. -/
theorem contact_limit [Countable E] (A : System u H φ) {m : Marks E J} {x : I → E}
    (hr : Regular m x) (hp : Represents φ m P) (hx : ∀ i, values u X i = φ (x i))
    (hne : ∀ i, values u X i ≠ 0) :
    Limits (fun z => contactStep P X z / A.D.s z) (once A m x) := by
  have hX (i) : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => X n i) = φ (x i) := hx i
  have ht := (unionTest A.asLimit hr hp hX).truncated
  have he := regular_stages hr hp hx
  have hn : ∀ᶠ n in u, ∀ i, X n i ≠ 0 :=
    eventually_all.mpr fun i => Ultrafield.mk_ne_zero.mp (hne i)
  intro v
  have gap : Joint.gap A.asLimit v = A.spacing v :=
    tendsto_nhds_unique (Joint.gap_limit A.asLimit v) (A.spacing_limit v)
  have hl := ht.lim v
  rw [gap] at hl
  refine hl.congr' ?_
  filter_upwards [v.tendsto_fst.eventually (he.and hn)] with z hz
  simp only [Joint.once,contactStep,hz.1,true_and,hits_iff _ hz.1 hz.2]
  rfl

omit [∀ i, Nonempty (J i)] in
/-- The distribution of the actual union of bad primes is the
Radon measure with this pointwise density. -/
theorem contact_measure [Countable E] (A : System u H φ) {m : Marks E J} {x : I → E}
    (hr : Regular m x) (hp : Represents φ m P) (hx : ∀ i, values u X i = φ (x i))
    (hne : ∀ i, values u X i ≠ 0)
    (W : Window u H (weight (F := fun _ => ℚ))) (hW : W.d = contactStep P X) :
    Continuous (once A m x) ∧
      (W.mass A.growth (fun z => z.2.weight_pos)).μ =
        A.D.μ.withDensity (fun v => ENNReal.ofReal (once A m x v)) := by
  have hl : Limits (fun z => W.d z / A.D.s z) (once A m x) := by
    rw [hW]
    exact contact_limit A hr hp hx hne
  obtain ⟨g,hg,_,hm⟩ := W.withDensity A.growth (fun z => z.2.weight_pos) A.D
    (A.D.automatic fun v => ⟨_,hl v⟩)
  have he : once A m x = g := funext fun v => tendsto_nhds_unique (hl v) (hg v)
  rw [he]
  exact ⟨g.continuous,hm⟩

omit [∀ i, Nonempty (J i)] in
theorem once_integral [Countable E] (A : System u H φ) {m : Marks E J} {x : I → E}
    (hr : Regular m x) (hp : Represents φ m P) (hx : ∀ i, values u X i = φ (x i))
    (hne : ∀ i, values u X i ≠ 0) :
    Integrable (once A m x) A.D.μ ∧
      Tendsto (fun n => radical (P n) (X n) / H n) u (𝓝 (∫ v, once A m x v ∂A.D.μ)) := by
  have hX (i) : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => X n i) = φ (x i) := hx i
  have hn : ∀ i, x i ≠ 0 := fun i => (map_ne_zero φ).mp (by rw [← hx]; exact hne i)
  have hu₀ := unionIntegral (m := m) (x := x) (P := P) (X := X) A.asLimit hr hn hp hX
  have gap (v : A.asLimit.V) : Joint.gap A.asLimit v = A.spacing v :=
    tendsto_nhds_unique (Joint.gap_limit A.asLimit v) (A.spacing_limit v)
  simp only [gap] at hu₀
  unfold once
  exact hu₀

/-- The height and the truncated maximum are integrated against the same
measure. The separate contact window describes this last integral as a
mass. Both measures are on the same topological fibre. -/
structure OnFibre (hh : Tendsto H u atTop) (P : ι → Marks ℚ J) (X : ι → I → ℚ)
    (A : System u H φ) (m : Marks E J) (x : I → E) : Prop where
  coeffs : Represents φ m P
  points : ∀ i, values u X i = φ (x i)
  integrable_height : Integrable (totalHeight A J x) A.D.μ
  integrable_count : Integrable (once A m x) A.D.μ
  height_limit : Tendsto (fun n => weighted J (fun i => height (X n i)) / H n) u
    (𝓝 (∫ v, totalHeight A J x v ∂A.D.μ))
  count_limit : Tendsto (fun n => radical (P n) (X n) / H n) u
    (𝓝 (∫ v, once A m x v ∂A.D.μ))
  inequality : (∫ v, totalHeight A J x v ∂A.D.μ) ≤ ∫ v, once A m x v ∂A.D.μ
  union_mass : ∃ W : Window u H (weight (F := fun _ => ℚ)), W.d = contactStep P X ∧
    Continuous (once A m x) ∧
    (W.mass hh (fun z => z.2.weight_pos)).μ =
      A.D.μ.withDensity (fun v => ENNReal.ofReal (once A m x v)) ∧
    (∫ v, once A m x v ∂A.D.μ) =
      (W.mass hh (fun z => z.2.weight_pos)).μ.real (⋃ i, patch u (rowSet P X i))

omit [∀ i, Nonempty (J i)] in
theorem JointBound.onFibre [Countable E] (A : System u H φ) {m : Marks E J} {x : I → E}
    (h : JointBound u H P X) (hp : Represents φ m P) (hx : ∀ i, values u X i = φ (x i))
    (hne : ∀ i, values u X i ≠ 0) : OnFibre A.growth P X A m x := by
  have hX (i) : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => X n i) = φ (x i) := hx i
  have hr := regular_lift h.1 hp hx
  have hu := once_integral A hr hp hx hne
  let f (i : I) (v : RatFibre u) := size (A.abs v) (x i)
  let w i := (Fintype.card (J i) : ℝ) - 1
  have hi₀ (i) := Joint.numberHeight A.asLimit (hX i)
  have hi (i) : Integrable (f i) A.D.μ ∧
      Tendsto (fun n => height (X n i) / H n) u (𝓝 (∫ v, f i v ∂A.D.μ)) := hi₀ i
  have hw (i) := (hi i).1.const_mul (w i)
  have hw' : (∫ v, totalHeight A J x v ∂A.D.μ) = weighted J
      (fun i => ∫ v, f i v ∂A.D.μ) := by
    change (∫ v, ∑ i, w i * f i v ∂A.D.μ) = _
    rw [integral_finsetSum _ (fun i _ => hw i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  refine ⟨hp,hx,integrable_finsetSum _ (fun i _ => hw i),hu.1,?_,hu.2,?_,?_⟩
  · rw [hw']
    refine (tendsto_finsetSum Finset.univ (fun i _ => (hi i).2.const_mul (w i))).congr fun n => ?_
    simp only [weighted, Finset.sum_div, mul_div_assoc,w]
  · obtain ⟨_,a,r,ha,ht,hb⟩ := h
    have he : a = fun i => ∫ v, f i v ∂A.D.μ :=
      funext fun i => tendsto_nhds_unique (ha i) (hi i).2
    rw [hw',← he,← tendsto_nhds_unique ht hu.2]
    exact hb
  · obtain ⟨W,hW,_,_,hw,_⟩ := h.window A.growth
    obtain ⟨hc,hd⟩ := contact_measure A hr hp hx hne W hW
    exact ⟨W,hW,hc,hd,tendsto_nhds_unique hu.2 hw⟩

omit [Nonempty I] [∀ i, Nonempty (J i)] in
/-- Choose a countable common field and a system of places before any
independence or separation hypotheses are imposed. -/
theorem realize_marks (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hp : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) :
    ∃ (E : Type) (_ : Field E) (_ : Countable E) (φ : E →+* Q u) (_ : System u H φ)
      (m : Marks E J) (x : I → E), Represents φ m P ∧ ∀ i, values u X i = φ (x i) := by
  let B := (Σ i, Option (J i)) × Bool
  let c (a : B) : Q u :=
    Ultrafield.mk (fun n => coeff (P n a.1.1 a.1.2) a.2)
  let y := values u X
  let L := adjoin ℚ (Set.range y ∪ Set.range c)
  have : Algebra.EssFiniteType ℚ L :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite ((Set.finite_range y).union (Set.finite_range c)))
  have := countableField L
  have hl : L.toSubfield ≤ Ultrafield.bddHeight hh := by
    refine adjoin_le_subfield _ _ ?_ ?_
    · rintro _ ⟨r,rfl⟩
      change (r : Q u) ∈ Ultrafield.bddHeight hh
      rw [← map_ratCast (Ultrafield.bddHeight hh).subtype]
      exact (r : Ultrafield.bddHeight (F := fun _ => ℚ) hh).2
    · rintro _ (⟨i,rfl⟩|⟨a,rfl⟩)
      · exact Ultrafield.mk_mem_bddHeight.mpr (hb i)
      · exact small_le hh (mk_mem_small.mpr (hp _ _ _))
  let ψ := L.val.toRingHom
  obtain ⟨A⟩ := Adelic.ordinary hh ψ (fun t => Ultrafield.mem_bddHeight.mp (hl t.property))
  let a i j b : L := ⟨c (⟨i,j⟩,b), subset_adjoin _ _ (.inr (Set.mem_range_self _))⟩
  let m : Marks L J := fun i j => (a i j true, a i j false)
  let x i : L := ⟨y i,subset_adjoin _ _ (.inl (Set.mem_range_self _))⟩
  exact ⟨L,inferInstance,inferInstance,ψ,A,m,x,
    (fun i j b => by cases b <;> rfl),fun i => rfl⟩

/-- The full statement of §3 on a common spectral fibre. The ambient
field of height-bounded germs need not itself be countable. -/
theorem joint_on_fibre (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hy : AlgebraicIndependent (k hh) (values u X))
    (hp : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b))
    (hm : ∀ᶠ n in u, Separated (P n)) :
    ∃ (E : Type) (_ : Field E) (_ : Countable E) (φ : E →+* Q u) (A : System u H φ)
      (m : Marks E J) (x : I → E), OnFibre hh P X A m x := by
  obtain ⟨E,_,_,φ,A,m,x,hm',hx⟩ := realize_marks hh hb hp
  exact ⟨E,inferInstance,inferInstance,φ,A,m,x,(joint hh hb hy hp hm).onFibre A hm' hx hy.ne_zero⟩

end VojtaGVF.Marked

end MarkedSpace
