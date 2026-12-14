module

public import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import Mathlib.Topology.Algebra.Order.Field
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Positivity
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import all OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.IndependentReductions
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

section Small
open Filter Topology
namespace VojtaGVF.Sequences

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra.IsAlgebraic ℚ (F i)]
  {H R : ι → ℝ}

/-- Height o(H) for an actual family of coordinates. -/
def Tiny (u : Ultrafilter ι) (H : ι → ℝ) (x : ∀ i, F i) : Prop :=
  Tendsto (fun n => height (x n) / H n) u (𝓝 0)

omit [∀ i, Algebra.IsAlgebraic ℚ (F i)] in
theorem tiny_mk (u : Ultrafilter ι) (H : ι → ℝ) (x : ∀ i, F i) :
    Tiny u H (Ultrafield.mk (u := u) x).rep ↔ Tiny u H x :=
  tendsto_congr' ((Ultrafield.eventually_rep_mk u x).mono fun _ h => by dsimp only; rw [h])

omit [∀ i, Algebra.IsAlgebraic ℚ (F i)] in
theorem tiny_bound (hh : Tendsto H u atTop) {x : ∀ i, F i} {b : ι → ℝ}
    (hb : Tendsto b u (𝓝 0)) (h : ∀ᶠ n in u, height (x n) / H n ≤ b n) : Tiny u H x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    ((hh.eventually (eventually_ge_atTop 0)).mono fun _ hn => div_nonneg (height_nonneg _) hn) h

omit [∀ i, Algebra.IsAlgebraic ℚ (F i)] in
theorem Tiny.increase {x : ∀ i, F i} (h : Tiny u R x)
    (hr : Tendsto R u atTop) (hh : Tendsto H u atTop) (hRH : ∀ᶠ n in u, R n ≤ H n) :
    Tiny u H x := by
  apply tiny_bound hh h
  filter_upwards [hr.eventually (eventually_gt_atTop 0), hRH] with n hn he
  exact div_le_div_of_nonneg_left (height_nonneg _) hn he

/-- The small field k. It lives in the ring of germs for exact eventual
equality, even when the normalized logarithms cannot distinguish two germs. -/
def small (hh : Tendsto H u atTop) : Subfield (Ultrafield u F) where
  carrier := {x | Tiny u H x.rep}
  zero_mem' := by
    rw [← map_zero Ultrafield.mk]
    exact (tiny_mk _ _ _).mpr (by simp [Tiny])
  one_mem' := by
    rw [← map_one Ultrafield.mk]
    exact (tiny_mk _ _ _).mpr (by simp [Tiny])
  neg_mem' := by
    intro a ha
    change Tiny u H a.rep at ha
    rw [← Ultrafield.mk_rep a, ← map_neg]
    exact (tiny_mk _ _ _).mpr (by simpa only [Tiny,Pi.neg_apply,height_neg] using ha)
  inv_mem' := by
    intro a ha
    change Tiny u H a.rep at ha
    rw [← Ultrafield.mk_rep a, ← Ultrafield.mk_inv]
    exact (tiny_mk _ _ _).mpr (by simpa only [Tiny,Pi.inv_apply,height_inv] using ha)
  mul_mem' := by
    intro a b ha hb
    rw [← Ultrafield.mk_rep a, ← Ultrafield.mk_rep b, ← map_mul]
    change Tiny u H a.rep at ha
    change Tiny u H b.rep at hb
    have ht := Tendsto.add ha hb
    rw [add_zero] at ht
    refine (tiny_mk _ _ _).mpr (tiny_bound hh ht ?_)
    filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right (height_mul_le ..) hn
  add_mem' := by
    intro a b ha hb
    rw [← Ultrafield.mk_rep a, ← Ultrafield.mk_rep b, ← map_add]
    change Tiny u H a.rep at ha
    change Tiny u H b.rep at hb
    have ht := (hh.const_div_atTop (Real.log 2)).add (Tendsto.add ha hb)
    rw [add_zero, add_zero] at ht
    refine (tiny_mk _ _ _).mpr (tiny_bound hh ht ?_)
    filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (height_add_le ..) hn

theorem mk_mem_small {hh : Tendsto H u atTop} {x : ∀ i, F i} :
    Ultrafield.mk x ∈ small hh ↔ Tiny u H x := tiny_mk _ _ _

theorem small_le (hh : Tendsto H u atTop) :
    small (F := F) hh ≤ Ultrafield.bddHeight hh := by
  intro x hx
  change Tendsto _ _ (𝓝 (0 : ℝ)) at hx
  refine Ultrafield.mem_bddHeight.mpr ⟨1, ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds one_pos),hh.eventually (eventually_gt_atTop 0)]
    with n hn hn'
  exact (div_le_iff₀ hn').mp (le_of_lt hn)

theorem small_mono (hr : Tendsto R u atTop) (hh : Tendsto H u atTop)
    (hRH : ∀ᶠ n in u, R n ≤ H n) : small (F := F) hr ≤ small hh :=
  fun _ h => Tiny.increase h hr hh hRH

abbrev Q (u : Ultrafilter ι) := Ultrafield u (fun _ => ℚ)

abbrev k (hh : Tendsto H u atTop) : Subfield (Q u) := small hh

abbrev values (u : Ultrafilter ι) {I : Type} (X : ι → I → ℚ) (i : I) : Q u :=
  Ultrafield.mk (fun n => X n i)

end VojtaGVF.Sequences

end Small

section Global
open Filter Topology
namespace VojtaGVF.Global
open Sequences

variable {ι I J : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  [Fintype I] [Fintype J]

abbrev L (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (hh : Tendsto H u atTop) := ↥(Ultrafield.bddHeight (F := F) hh)

def atStage (x : I → L F hh) (n : ι) (i : I) := (x i).val.rep n

def raw (x : I → L F hh) : ℝ :=
  limUnder u (fun n => projectiveHeight (atStage hh x n) / H n)

open scoped Classical in
/-- The stage convention at the zero tuple is 0. At the limit we
explicitly give it the value −∞ in the tuple-height axioms. -/
def h (x : I → L F hh) : WithBot ℝ := if x = 0 then ⊥ else ↑(raw hh x)

theorem raw_limit (x : I → L F hh) :
    Tendsto (fun n => projectiveHeight (atStage hh x n) / H n) u (𝓝 (raw hh x)) := by
  choose C hC using fun i => Ultrafield.mem_bddHeight.mp (x i).2
  let f n := projectiveHeight (atStage hh x n) / H n
  have hb : Set.Icc 0 (∑ i, C i) ∈ u.map f := by
    change ∀ᶠ n in u, f n ∈ Set.Icc _ _
    filter_upwards [eventually_all.mpr hC, hh.eventually (eventually_gt_atTop 0)] with n hn hH
    refine ⟨div_nonneg (projectiveHeight_nonneg _) hH.le, (div_le_iff₀ hH).mpr ?_⟩
    rw [Finset.sum_mul]
    exact (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans
      (Finset.sum_le_sum fun i _ => hn i))
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hb
  have hr' : Tendsto f u (𝓝 r) := hr
  rw [show raw hh x = r from hr'.limUnder_eq]
  exact hr'

theorem represented {x : I → L F hh} {X : ∀ n, I → F n}
    (hX : ∀ i, Ultrafield.mk (fun n => X n i) = (x i).val) :
    Tendsto (fun n => projectiveHeight (X n) / H n) u (𝓝 (raw hh x)) := by
  refine (raw_limit hh x).congr' ?_
  filter_upwards [eventually_all.mpr (fun i => Ultrafield.mk_eq_iff.mp (hX i))] with n hn
  rw [show atStage hh x n = X n from (funext hn).symm]

omit [Fintype I] in
theorem eventually_nonzero {x : I → L F hh} (hx : x ≠ 0) :
    ∀ᶠ n in u, atStage hh x n ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have he : ∀ᶠ n in u, (x i).val.rep n ≠ 0 := Ultrafield.mk_ne_zero.mp (by
    rw [Ultrafield.mk_rep]
    exact (map_ne_zero (Ultrafield.bddHeight hh).subtype).mpr hi)
  exact he.mono fun n hn h => hn (congrFun h i)

theorem bot_iff (x : I → L F hh) : h hh x = ⊥ ↔ x = 0 := by
  classical
  simp [h]

theorem of_ne {x : I → L F hh} (hx : x ≠ 0) : h hh x = ↑(raw hh x) := by
  classical
  exact ite_eq_right hx

theorem constant [Nonempty I] (a : L F hh) (ha : a ≠ 0) :
    h hh (fun _ : I => a) = 0 := by
  have hn : (fun _ : I => a) ≠ 0 := fun he => ha (congrFun he (Classical.arbitrary _))
  have h0 : raw hh (fun _ : I => a) = 0 := tendsto_nhds_unique (raw_limit _ _)
    (tendsto_const_nhds.congr fun n => by
      change 0 = projectiveHeight (fun _ : I => a.val.rep n) / H n
      rw [projectiveHeight_const,zero_div])
  rw [of_ne _ hn,h0,WithBot.coe_zero]

theorem mono {x : I → L F hh} {y : J → L F hh} (hs : Set.range x ⊆ Set.range y) :
    h hh x ≤ h hh y := by
  classical
  by_cases hx : x = 0
  · rw [(bot_iff _ _).mpr hx]; exact bot_le
  have hy : y ≠ 0 := by
    intro he
    apply hx
    funext i
    obtain ⟨j,hj⟩ := hs (Set.mem_range_self i)
    exact hj.symm.trans (congrFun he j)
  rw [of_ne _ hx,of_ne _ hy,WithBot.coe_le_coe]
  refine le_of_tendsto_of_tendsto (raw_limit hh x) (raw_limit hh y) ?_
  filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
  apply div_le_div_of_nonneg_right _ hn
  refine projectiveHeight_mono (Set.finite_range _) ?_
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hs (Set.mem_range_self i)
  exact ⟨j,by simp only [atStage,hj]⟩

theorem perm (x : I → L F hh) (e : J ≃ I) : h hh (x ∘ e) = h hh x := by
  have he : Set.range (x ∘ e) = Set.range x := e.surjective.range_comp x
  exact le_antisymm (mono hh he.le) (mono hh he.ge)

theorem concat (x : I → L F hh) (y : J → L F hh) :
    h hh x ≤ h hh (Sum.elim x y) := by
  apply mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Sum.inl i,rfl⟩

def products {K : Type} [Field K] (x : I → K) (y : J → K) (a : I × J) := x a.1 * y a.2

theorem tensor (x : I → L F hh) (y : J → L F hh) :
    h hh (products x y) = h hh x + h hh y := by
  by_cases hx : x = 0
  · have hz : products x y = 0 := by ext; simp [products,hx]
    rw [(bot_iff _ _).mpr hx,(bot_iff _ _).mpr hz,WithBot.bot_add]
  by_cases hy : y = 0
  · have hz : products x y = 0 := by ext; simp [products,hy]
    rw [(bot_iff _ _).mpr hy,(bot_iff _ _).mpr hz,WithBot.add_bot]
  have hp : products x y ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
    exact fun he => mul_ne_zero hi hj (congrFun he (i,j))
  let p n := products (atStage hh x n) (atStage hh y n)
  have ht : Tendsto (fun n => projectiveHeight (p n) / H n) u (𝓝 (raw hh (products x y))) := by
    refine represented hh (X := p) fun a => ?_
    change Ultrafield.mk ((x a.1).val.rep * (y a.2).val.rep) = _
    rw [map_mul,Ultrafield.mk_rep,Ultrafield.mk_rep]
    rfl
  rw [of_ne _ hp,of_ne _ hx,of_ne _ hy,← WithBot.coe_add]
  refine congrArg _ (tendsto_nhds_unique ht (((raw_limit hh x).add (raw_limit hh y)).congr' ?_))
  filter_upwards [eventually_nonzero hh hx,eventually_nonzero hh hy] with n hnx hny
  have hprod : Height.logHeight (p n) = Height.logHeight (atStage hh x n) +
      Height.logHeight (atStage hh y n) := Height.logHeight_fun_mul_eq hnx hny
  simp only [projectiveHeight_eq (Set.finite_range _),hprod,add_div]

open Emb in
private lemma add_stage {K : Type} [Field K] [NumberField K] (x y : I → K) :
    projectiveHeight (x+y) ≤ Real.log 2 + projectiveHeight (Sum.elim x y) := by
  by_cases hz : x + y = 0
  · rw [hz,projectiveHeight_zero]
    exact add_nonneg (Real.log_nonneg (by norm_num)) (projectiveHeight_nonneg _)
  have hxy := Set.finite_range (Sum.elim x y)
  refine (projectiveHeight_le (Set.finite_range _) hz
    ((light_arch (K := K) (Real.log 2)).add (light_logs hxy)) (fun w i => ?_)).trans_eq ?_
  · exact w.abv_add_le (w.abv_le_exp_logs hxy (.inl i)) (w.abv_le_exp_logs hxy (.inr i))
  rw [mean_add,mean_arch,mean_logs hxy]

/-- The archimedean log 2 disappears. This is axiom (iv) with e = 0. -/
theorem add (x y : I → L F hh) :
    h hh (x+y) ≤ h hh (Sum.elim x y) := by
  by_cases hz : x + y = 0
  · rw [(bot_iff _ _).mpr hz]; exact bot_le
  have hc : Sum.elim x y ≠ 0 := by
    intro he
    apply hz
    funext i
    exact (congrArg₂ (· + ·) (congrFun he (.inl i)) (congrFun he (.inr i))).trans (zero_add _)
  rw [of_ne _ hz,of_ne _ hc,WithBot.coe_le_coe]
  have ha := represented hh (x := x+y) (X := fun n => atStage hh x n + atStage hh y n)
    (fun i => by
      change Ultrafield.mk ((x i).val.rep + (y i).val.rep) = _
      rw [map_add,Ultrafield.mk_rep,Ultrafield.mk_rep]
      rfl)
  have hb := (hh.const_div_atTop (Real.log 2)).add (raw_limit hh (Sum.elim x y))
  rw [zero_add] at hb
  refine le_of_tendsto_of_tendsto ha hb ?_
  filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
  have he : atStage hh (Sum.elim x y) n = Sum.elim (atStage hh x n) (atStage hh y n) :=
    funext fun a => by cases a <;> rfl
  rw [he,← add_div]
  exact div_le_div_of_nonneg_right (add_stage ..) hn

/-- A tuple formulation of the GVF axioms, for arbitrary finite nonempty
index sets. In particular the multiplication law includes the zero tuple. -/
structure Axioms {K : Type} [Field K] (a : ∀ {B : Type} [Fintype B], (B → K) → WithBot ℝ) : Prop where
  zero {B : Type} [Fintype B] (x : B → K) : a x = ⊥ ↔ x = 0
  one : a (fun _ : Bool => (1 : K)) = 0
  reindex {B D : Type} [Fintype B] [Fintype D] (x : B → K) (e : D ≃ B) : a (x ∘ e) = a x
  inclusion {B D : Type} [Fintype B] [Fintype D] (x : B → K) (y : D → K) : a x ≤ a (Sum.elim x y)
  products_eq {B D : Type} [Fintype B] [Fintype D] (x : B → K) (y : D → K) :
    a (products x y) = a x + a y
  triangle {B : Type} [Fintype B] (x y : B → K) : a (x+y) ≤ a (Sum.elim x y)
  singleton (x : K) : x ≠ 0 → a (fun _ : Unit => x) = 0

theorem gvf : Axioms (K := L F hh) (fun x => h hh x) where
  zero := bot_iff hh
  one := constant hh 1 one_ne_zero
  reindex := perm hh
  inclusion := concat hh
  products_eq := tensor hh
  triangle := add hh
  singleton := constant hh

def number (x : L F hh) : ℝ :=
  raw hh (fun o : Option Unit => o.elim 1 (fun _ => x))

theorem number_limit {x : L F hh} {X : ∀ n, F n} (hx : Ultrafield.mk X = x.val) :
    Tendsto (fun n => height (X n) / H n) u (𝓝 (number hh x)) := by
  refine represented hh (x := fun o : Option Unit => o.elim 1 (fun _ => x))
    (X := fun n (o : Option Unit) => o.elim 1 (fun _ => X n)) ?_
  rintro (_|_)
  · exact map_one _
  · exact hx

theorem number_eq (x : L F hh) :
    h hh (fun o : Option Unit => o.elim 1 (fun _ => x)) = ↑(number hh x) :=
  of_ne hh (fun he => one_ne_zero (congrFun he none))

theorem small_iff (x : L F hh) :
    x.val ∈ small hh ↔ number hh x = 0 := by
  have ht := number_limit hh (x := x) (Ultrafield.mk_rep _)
  exact ⟨fun h => tendsto_nhds_unique ht h,fun h => by rw [h] at ht; exact ht⟩

end VojtaGVF.Global

end Global

section Roots
open Filter Topology Polynomial
namespace VojtaGVF.Sequences

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra.IsAlgebraic ℚ (F i)]
  {H : ι → ℝ}

/-- Root estimates before choosing any particular filter quotient. The
ambient ring may have zero divisors. The lifted monic relation is exact
eventually, as opposed to just having small value. -/
theorem root_estimate {R K E : Type} [CommRing R] [Nontrivial R] [Field K] [Field E]
    [Algebra K E] {l : Filter ι} (m : ((i : ι) → F i) →+* R)
    (surj : Function.Surjective m) (hz : ∀ y, m y = 0 → ∀ᶠ n in l, y n = 0)
    (ρ : E →+* R) {x : E} {y : (i : ι) → F i} (hy : m y = ρ x)
    (hx : IsAlgebraic K x) :
    ∃ (s : Finset ℕ) (a : ℕ → ∀ i, F i), (∀ j, ∃ b : K, m (a j) = ρ (algebraMap K E b)) ∧
      ∀ᶠ n in l, height (y n) ≤ Real.log 2 + ∑ j ∈ s, height (a j n) := by
  classical
  obtain ⟨p, hp, hx⟩ := hx.isIntegral
  have hl : p.map (ρ.comp (algebraMap K E)) ∈ Polynomial.lifts m :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun _ => surj _
  obtain ⟨q, he, _, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hp.map _)
  have hur : m (q.eval y) = 0 := by
    rw [← Polynomial.eval_map_apply, he, hy, ← Polynomial.map_map, eval_map_apply, eval_map]
    rw [hx,map_zero]
  let s := insert (q.natDegree+1) q.support
  refine ⟨s, q.coeff, fun j => ?_, ?_⟩
  · refine ⟨p.coeff j, ?_⟩
    rw [← coeff_map, he, coeff_map]; rfl
  filter_upwards [hz _ hur] with n hn
  let e := Pi.evalRingHom F n
  have hr : (q.map e).IsRoot (y n) := (eval_map_apply e y).trans hn
  refine (height_root_le (hq.map e).ne_zero hr).trans (add_le_add le_rfl
    ((projectiveHeight_le_affineHeight _).trans ?_))
  apply affineHeight_le_sum_of_cover (y := fun j (_ : Unit) => q.coeff j n)
    (fun _ _ => Set.finite_range_const)
  intro i
  rw [coeff_map]
  by_cases hi : i ∈ q.support
  · exact ⟨i, Finset.mem_insert_of_mem hi, (), rfl⟩
  · refine ⟨q.natDegree+1, Finset.mem_insert_self .., (), ?_⟩
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
      not_not.mp (mt mem_support_iff.mpr hi), map_zero]
    rfl

/-- A single monic equation of germs controls the actual heights of its roots
on a set belonging to the ultrafilter. We need no choice of coherent roots. -/
theorem root_bound {S : Subfield (Ultrafield u F)} {x : Ultrafield u F}
    (hx : IsAlgebraic S x) :
    ∃ (s : Finset ℕ) (a : ℕ → ∀ i, F i), (∀ j, Ultrafield.mk (a j) ∈ S) ∧
      ∀ᶠ n in u, height (x.rep n) ≤ Real.log 2 + ∑ j ∈ s, height (a j n) := by
  obtain ⟨s,a,ha,he⟩ := root_estimate (l := u) (F := F) Ultrafield.mk
    Ultrafield.mk_surjective (fun _ => Ultrafield.mk_eq_zero.mp) (RingHom.id _)
    (Ultrafield.mk_rep x) hx
  refine ⟨s,a,fun j => ?_,he⟩
  obtain ⟨b,hb⟩ := ha j
  rw [hb]
  exact b.prop

theorem small_relativelyClosed (hh : Tendsto H u atTop) {x : Ultrafield u F}
    (hx : IsAlgebraic (small (F := F) hh) x) : x ∈ small hh := by
  obtain ⟨s,a,ha,he⟩ := root_bound hx
  have ht := (hh.const_div_atTop (Real.log 2)).add
    (tendsto_finsetSum (f := fun j n => height (a j n) / H n)
      (a := fun _ => 0) s fun j _ => mk_mem_small.mp (ha j))
  rw [Finset.sum_const_zero, add_zero] at ht
  apply tiny_bound hh ht
  filter_upwards [he, hh.eventually (eventually_ge_atTop 0)] with n hn hH
  rw [← Finset.sum_div, ← add_div]
  exact div_le_div_of_nonneg_right hn hH

theorem bdd_relativelyClosed (hh : Tendsto H u atTop) {x : Ultrafield u F}
    (hx : IsAlgebraic (Ultrafield.bddHeight (F := F) hh) x) : x ∈ Ultrafield.bddHeight hh := by
  obtain ⟨s,a,ha,he⟩ := root_bound hx
  choose C hC using fun j => Ultrafield.mk_mem_bddHeight.mp (ha j)
  refine Ultrafield.mem_bddHeight.mpr ⟨Real.log 2 + ∑ j ∈ s, C j, ?_⟩
  filter_upwards [he, hh.eventually (eventually_ge_atTop 1),
    (eventually_all_finset s).mpr (fun j _ => hC j)] with n hn hH hc
  rw [add_mul, Finset.sum_mul]
  exact hn.trans (add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hH)
    (Finset.sum_le_sum hc))

/-- Applies in particular to the constant family over an algebraic closure of ℚ. -/
theorem bdd_algClosed [∀ i, IsAlgClosed (F i)] (hh : Tendsto H u atTop) :
    IsAlgClosed ↥(Ultrafield.bddHeight (F := F) hh) := by
  let S := Ultrafield.bddHeight (F := F) hh
  have := DenseOpen.WittTransfer.Growth.ultra_closed (F := F) u
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map S.subtype)
    (by rw [hp.degree_map]; exact hirr.degree_pos.ne')
  have he : IsAlgebraic S x := ⟨p, hp.ne_zero, by
    rw [aeval_def]; exact (eval_map S.subtype x).symm.trans hx⟩
  let y : S := ⟨x, bdd_relativelyClosed hh he⟩
  exact ⟨y, S.subtype.injective (by rw [← eval_map_apply, map_zero]; exact hx)⟩

/-- A fixed nonzero rational polynomial has only finitely many rational
roots. One of them is selected by the ultrafilter, even without bounds. -/
theorem rat_relativelyClosed {x : Q u} (hx : IsAlgebraic ℚ x) :
    ∃ a : ℚ, algebraMap ℚ (Q u) a = x := by
  classical
  obtain ⟨p, hp, hx⟩ := hx
  let d : ℚ →+* (ι → ℚ) := RingHom.pi fun _ => RingHom.id _
  let m : (ι → ℚ) →+* Q u := Ultrafield.mk
  have he : m.comp d = algebraMap ℚ (Q u) := RingHom.ext_rat _ _
  have hv : m ((p.map d).eval x.rep) = 0 := by
    rw [← eval_map_apply, Polynomial.map_map, he, show m x.rep = x from Ultrafield.mk_rep _, eval_map]
    exact hx
  by_contra! hn
  have hall : ∀ᶠ i in u, ∀ a ∈ p.roots.toFinset, a ≠ x.rep i :=
    (eventually_all_finset _).mpr fun a _ => Ultrafilter.eventually_not.mpr fun ha =>
      hn a (by rw [← he]; exact Ultrafield.mk_eq_iff.mpr ha)
  obtain ⟨i,hi,hj⟩ := (hall.and (Ultrafield.mk_eq_zero.mp hv)).exists
  have hr : p.IsRoot (x.rep i) := by
    let e := Pi.evalRingHom (fun _ : ι => ℚ) i
    have h := (eval_map_apply e x.rep (p := p.map d)).trans hj
    rw [Polynomial.map_map, show e.comp d = RingHom.id _ from RingHom.ext_rat _ _, Polynomial.map_id] at h
    exact h
  exact hi _ (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hr)) rfl

end VojtaGVF.Sequences

end Roots

section Northcott
open Filter Topology Polynomial
namespace VojtaGVF.Sequences

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private theorem finite_polys (r : ℕ) (C : ℝ) :
    {p : ℚ[X] | p.natDegree ≤ r ∧ affineHeight p.coeff ≤ C}.Finite := by
  let f (p : ℚ[X]) (j : Fin (r+1)) := p.coeff j.val
  apply Set.Finite.of_finite_image (f := f)
  · refine (Set.Finite.pi' (ι := Fin (r+1)) (fun _ =>
      NumberField.finite_setOfPred_logHeight₁_le ℚ C)).subset ?_
    rintro _ ⟨p,hp,rfl⟩ j
    have h := (height_le_affineHeight p.finite_range_coeff j.val).trans hp.2
    change Height.logHeight₁ (p.coeff j.val) ≤ C
    simpa only [height_eq, Module.finrank_self,Nat.cast_one,div_one] using h
  intro p hp q hq e
  ext j
  by_cases h : j ≤ r
  · exact congrFun e ⟨j,Nat.lt_succ_of_le h⟩
  rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (lt_of_not_ge h)),
    coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (lt_of_not_ge h))]

/-- Bounded absolute degree and bounded *unscaled* height force a fixed
rational polynomial on a large set, even as the number fields vary. -/
theorem algebraic_of_bounded {r : ℕ} (hd : ∀ i, Module.finrank ℚ (F i) ≤ r)
    {x : ∀ i, F i} {B : ℝ} (hb : ∀ᶠ i in u, height (x i) ≤ B) :
    IsAlgebraic ℚ (Ultrafield.mk (u := u) x) := by
  let T := {p : ℚ[X] | p.natDegree ≤ r ∧ affineHeight p.coeff ≤ r * (Real.log 2 + B)}
  have : Finite T := (finite_polys _ _).to_subtype
  have ht : ∀ᶠ i in u, ∃ p : T, minpoly ℚ (x i) = p.val := by
    filter_upwards [hb] with i hi
    have hdeg := (minpoly.natDegree_le (A := ℚ) (x i)).trans (hd i)
    refine ⟨⟨_,hdeg,?_⟩,rfl⟩
    let f : F i →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    have h := affineHeight_minpoly_le (f (x i))
    rw [minpoly.algHom_eq f f.injective, height_map f] at h
    exact h.trans (mul_le_mul (Nat.cast_le.mpr hdeg) (add_le_add_right hi _)
      (add_nonneg (Real.log_nonneg (by norm_num)) (height_nonneg _)) (Nat.cast_nonneg _))
  obtain ⟨p,hp⟩ := Ultrafilter.eventually_exists_iff.mp ht
  obtain ⟨i,hi⟩ := hp.exists
  refine ⟨p.val,hi ▸ minpoly.ne_zero (Algebra.IsIntegral.isIntegral (x i)),?_⟩
  let m := (Ultrafield.mk (u := u) (F := F)).toRatAlgHom
  rw [show Ultrafield.mk x = m x from rfl,aeval_algHom_apply]
  apply Ultrafield.mk_eq_zero.mpr
  filter_upwards [hp] with j hj
  change (Pi.evalAlgHom ℚ F j) (Polynomial.aeval x p.val) = 0
  rw [← aeval_algHom_apply, ← hj]
  exact minpoly.aeval _ _

end VojtaGVF.Sequences

end Northcott
