module

public import VojtaGVF.Short
public import VojtaGVF.Valuations
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Descent

section MaxFrame
open Filter Topology Module KaehlerDifferential
open scoped Matrix
open Adelic MovingLine

variable {ι M E I J : Type} [Field M] [Field E] [CharZero M] [CharZero E]
  [Algebra M E] [Algebra.IsAlgebraic M E]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  [Fintype I] [DecidableEq I]
  (B : Basis I M Ω[M⁄ℚ]) (ψ : M →+* Global.L (Rational ι) hh)

open OAI.NumberTheory.Transcendence.Fields
variable (s : Finset M)

def delta (x : I → s) := B.det (fun i => dlog ℚ ((x i : s) : M))

abbrev Index := {x : I → s // delta B s x ≠ 0}

lemma exists_chart {z : I → M} (h : IsTranscendenceBasis ℚ z) (hs : ∀ i, z i ∈ s) :
    Nonempty (Index (kaehlerBasis h) s) :=
  ⟨fun i => ⟨_,hs i⟩,by
    change Marked.relative h z ≠ 0
    rw [Marked.relative_self]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (h.1.ne_zero i)⟩

variable {s}
def elements (j : Index B s) (i : I) := (j.val i).val

lemma full (j : Index B s) :
    LinearIndependent M (fun i => dlog ℚ (elements B j i)) ∧
      Submodule.span M (Set.range fun i => dlog ℚ (elements B j i)) = ⊤ :=
  (B.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr j.property)

def frame (j : Index B s) : Basis I M Ω[M⁄ℚ] :=
  Basis.mk (full B j).1 (full B j).2.ge

lemma frame_eq (j : Index B s) (i : I) : frame B j i = dlog ℚ (elements B j i) := by
  rw [frame,Basis.coe_mk]

lemma elements_ne (j : Index B s) (i : I) : elements B j i ≠ 0 := by
  intro hz
  exact (frame B j).ne_zero i (by rw [frame_eq,hz,dlog_zero])

def entry (j : Index B s) (x : M) (i : I) := (frame B j).coord i (dlog ℚ x)

/-- Cramer's rule for changing a single log coordinate. -/
lemma exchange (j : Index B s) (x : s) (i : I) :
    delta B s j.val * entry B j x.val i = delta B s (Function.update j.val i x) := by
  have h := LinearMap.congr_fun
    (B.det_smul_mk_coord_eq_det_update (full B j).1 (full B j).2.ge i) (dlog ℚ x.val)
  refine h.trans ?_
  change B.det (Function.update (fun k => dlog ℚ (elements B j k)) i (dlog ℚ x.val)) = _
  unfold delta
  congr 1
  funext k
  by_cases hk : k = i
  · simp [hk]
  simp [Function.update_of_ne hk,elements]

variable (s)

/-- A single frame over ℚ controls a finite list, hence also all the
places of any extension over the given rational place. -/
theorem maximal [Nonempty (Index B s)] :
    ∀ᶠ n in u, ∀ w : Place ℚ, ∃ j : Index B s, ∀ x ∈ s, ∀ i,
      w.abv ((ψ (entry B j x i)).val.rep n) ≤ 1 := by
  classical
  let A := fun j : I → s => (ψ (delta B s j)).val.rep
  have he (j : Index B s) (x : s) (i : I) :
      ∀ᶠ n in u, A j.val n * (ψ (entry B j x i)).val.rep n =
        A (Function.update j.val i x) n := by
    apply Ultrafield.mk_eq_mk (u := u)
      (x := A j.val * (ψ (entry B j x i)).val.rep) |>.mp
    have hx := congrArg ((Ultrafield.bddHeight hh).subtype.comp ψ) (exchange B j x i)
    rw [map_mul] at hx
    simp only [map_mul,A,Ultrafield.mk_rep]
    exact hx
  have hn (j : I → s) : ∀ᶠ n in u, A j n ≠ 0 ↔ delta B s j ≠ 0 := by
    have e : Ultrafield.mk (A j) = ((Ultrafield.bddHeight hh).subtype.comp ψ) (delta B s j) :=
      Ultrafield.mk_rep _
    by_cases h : delta B s j = 0
    · rw [h,map_zero] at e
      exact (Ultrafield.mk_eq_zero.mp e).mono fun n hn => by simp [h,hn]
    exact (Ultrafield.mk_ne_zero.mp (e ▸ (map_ne_zero _).mpr h)).mono fun n hn =>
      iff_of_true hn h
  filter_upwards [eventually_all.mpr hn,eventually_all.mpr fun j =>
    eventually_all.mpr fun x => eventually_all.mpr (he j x)] with n hz hr w
  obtain ⟨j₀⟩ := ‹Nonempty (Index B s)›
  have : Nonempty (I → s) := ⟨j₀.val⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => w.abv (A j n))
    Finset.univ_nonempty
  have hp := (w.abv.pos ((hz _).mpr j₀.property)).trans_le (hj j₀.val (Finset.mem_univ _))
  let a : Index B s := ⟨j,(hz j).mp ((map_ne_zero _).mp hp.ne')⟩
  refine ⟨a,fun x hx i => (mul_le_mul_iff_right₀ hp).mp ?_⟩
  rw [mul_one,← map_mul,hr a ⟨x,hx⟩ i]
  exact hj _ (Finset.mem_univ _)

end MaxFrame

section ExtendedBasis
open Filter Topology Module KaehlerDifferential
open scoped Matrix
open Adelic MovingLine Cotangent

variable {ι M E I J : Type} [Field M] [Field E] [CharZero M] [CharZero E]
  [Algebra M E] [Algebra.IsAlgebraic M E]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  [Fintype I] [DecidableEq I]
  (B : Basis I M Ω[M⁄ℚ]) (ψ : M →+* Global.L (Rational ι) hh)

open OAI.NumberTheory.Transcendence.Fields
variable {s : Finset M}

omit [Algebra.IsAlgebraic M E] [DecidableEq I] in
lemma independent (E : Type) [Field E] [CharZero E] [Algebra M E] :
    LinearIndependent E (change M E ∘ B) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  obtain ⟨g,hg⟩ := exists_extend_dual E ((Algebra.linearMap M E).comp (B.coord i))
  have e (j) : g (change M E (B j)) = if i = j then 1 else 0 := by
    change g (KaehlerDifferential.map ℚ ℚ M E (B j)) = _
    rw [hg]
    simp [Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have h := congrArg g ha
  simpa [map_sum,e] using h

omit [DecidableEq I] in
lemma spans (E : Type) [Field E] [CharZero E] [Algebra M E] [Algebra.IsAlgebraic M E] :
    ⊤ ≤ Submodule.span E (Set.range (change M E ∘ B)) := by
  rw [← span_dlog_of_algebraic ℚ M E, Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  have e : dlog ℚ (algebraMap M E x) = change M E (dlog ℚ x) := (map_dlog ℚ E x).symm
  change dlog ℚ (algebraMap M E x) ∈ Submodule.span E _
  rw [e,← B.sum_repr (dlog ℚ x),map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

def extend (E : Type) [Field E] [CharZero E] [Algebra M E] [Algebra.IsAlgebraic M E] :
    Basis I E Ω[E⁄ℚ] := Basis.mk (independent B E) (spans B E)

omit [DecidableEq I] in
lemma extend_eq (i : I) : extend B E i = change M E (B i) := by rw [extend,Basis.coe_mk]; rfl

omit [DecidableEq I] in
lemma extend_coord (i : I) (ω : Ω[M⁄ℚ]) :
    (extend B E).coord i (change M E ω) = algebraMap M E (B.coord i ω) := by
  classical
  have e : change M E ω = ∑ j, algebraMap M E (B.coord j ω) • extend B E j := by
    conv_lhs => rw [← B.sum_repr ω,map_sum]
    simp [LinearMap.map_smulₛₗ,extend_eq,Basis.coord_apply]
  rw [e,map_sum]
  simp [Basis.coord_apply,Finsupp.single_apply,Algebra.smul_def]

omit [DecidableEq I] in
lemma extend_matrix (D : Basis I M Ω[M⁄ℚ]) :
    (extend B E).toMatrix (extend D E) = (B.toMatrix D).map (algebraMap M E) := by
  ext i j
  rw [Basis.toMatrix_apply,extend_eq,Matrix.map_apply,Basis.toMatrix_apply]
  exact extend_coord B i (D j)

def row (j : Index B s) (y : E) (i : I) := (extend (frame B j) E).coord i (dlog ℚ y)

lemma row_eq (j : Index B s) (y : E) :
    ∑ i, row B j y i • dlog ℚ (algebraMap M E (elements B j i)) = dlog ℚ y := by
  have he (i : I) : dlog ℚ (algebraMap M E (elements B j i)) =
      extend (frame B j) E i := by
    rw [extend_eq,frame_eq]
    exact (map_dlog ℚ E _).symm
  simp_rw [he]
  exact (extend (frame B j) E).sum_repr _

lemma row_expand (j : Index B s) {y : E} (a : Expansion M y) (k : I) :
    row B j y k =
      ∑ i, a.a i * algebraMap M E (entry B j (i : M) k) := by
  rw [row,← a.eq,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,← map_dlog ℚ E]
  exact congrArg (a.a i * ·) (extend_coord _ k _)

lemma row_change (j l : Index B s) (y : E) :
    ((frame B j).toMatrix B * B.toMatrix (frame B l)).map (algebraMap M E) *ᵥ
      row B l y = row B j y := by
  rw [Basis.toMatrix_mul_toMatrix,← extend_matrix]
  exact Basis.toMatrix_mulVec_repr ..

end ExtendedBasis

section BoundedRows
open Filter Topology Module KaehlerDifferential
open scoped Matrix
open Adelic MovingLine Cotangent

variable {ι M E I J : Type} [Field M] [Field E] [CharZero M] [CharZero E]
  [Algebra M E] [Algebra.IsAlgebraic M E]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  [Fintype I] [DecidableEq I]
  (B : Basis I M Ω[M⁄ℚ]) (ψ : M →+* Global.L (Rational ι) hh)

open OAI.NumberTheory.Transcendence.Fields
variable {s : Finset M}

variable (φ : E →+* Ultrafield u F)
local notation "θ" => algebraMap M E
local notation "U" => Ultrafield.mk (u := u) (F := F)

def Over : Prop :=
  ∀ a, φ (θ a) = base hh F (ψ a)

omit [∀ i, NumberField (F i)] in
lemma mk_sum {A : Type} [Fintype A] (f : ∀ n, A → F n) :
    U (fun n => ∑ i, f n i) = ∑ i, U (fun n => f n i) := by
  have e : (fun n => ∑ i, f n i) = ∑ i, (fun n => f n i) := by
    ext n
    simp [Finset.sum_apply]
  rw [e,map_sum]

def R (n : ι) (j : Index B s) (y : E) (i : I) := (φ (row B j y i)).rep n

def below {K : Type} [Field K] [NumberField K] (v : Place K) : Place ℚ :=
  v.comap (algebraMap ℚ K)

variable {φ ψ} (h : Over hh ψ φ)
include h

omit [Algebra.IsAlgebraic M E] [CharZero M] [CharZero E] in
lemma cast (a : M) :
    U (fun n => algebraMap ℚ (F n) ((ψ a).val.rep n)) = φ (θ a) :=
  (base_mk hh (Ultrafield.mk_rep _)).symm.trans (h a).symm

lemma specialize_row (j : Index B s) {y : E} (a : Expansion M y) (k : I) :
    ∀ᶠ n in u, R B φ n j y k =
      ∑ i, (φ (a.a i)).rep n * algebraMap ℚ (F n) ((ψ (entry B j (i : M) k)).val.rep n) := by
  refine (Ultrafield.mk_eq_mk (u := u) (F := F) (x := (φ (row B j y k)).rep)
    (y := fun n => ∑ i, (φ (a.a i)).rep n *
      algebraMap ℚ (F n) ((ψ (entry B j (i : M) k)).val.rep n))).mp ?_
  rw [Ultrafield.mk_rep,row_expand B j a,map_sum,mk_sum (fun n i =>
    (φ (a.a i)).rep n * algebraMap ℚ (F n) ((ψ (entry B j (i : M) k)).val.rep n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = U ((φ (a.a i)).rep * fun n =>
    algebraMap ℚ (F n) ((ψ (entry B j (i : M) k)).val.rep n))
  rw [map_mul,map_mul,Ultrafield.mk_rep,cast hh h]

lemma control {y : E} (a : Expansion M y) (ha : a.t ⊆ s) :
    ∀ᶠ n in u, ∀ (j : Index B s) (w : Place (F n)),
      (∀ x ∈ s, ∀ i, (below w).abv ((ψ (entry B j x i)).val.rep n) ≤ 1) →
      ∀ k, w.abv (R B φ n j y k) ≤ amount φ a n w := by
  filter_upwards [eventually_all.mpr (fun j : Index B s => eventually_all.mpr
    (specialize_row hh B h j a))] with n hn j w hw k
  rw [hn]
  apply (w.abv.sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_mul]
  exact mul_le_of_le_one_right (w.abv.nonneg _) (by
    rw [← Place.abv_comap]; exact hw _ (ha i.property) k)

variable {A : Type} [Fintype A] (Y : A → E)

theorem bound_rows {z : I → M} (hz : IsTranscendenceBasis ℚ z) :
    let B := kaehlerBasis hz
    ∃ (s : Finset M) (C : ℝ), Nonempty (Index B s) ∧ 1 ≤ C ∧
      ∀ᶠ n in u, ∃ sel : Place ℚ → Index B s, ∀ (w : Place (F n)) (a : A) (i : I),
        w.abv (R B φ n (sel (below w)) (Y a) i) ≤ C := by
  classical
  let D := kaehlerBasis hz
  choose t c hc ht using fun a => expansions M φ (Y a)
  let s := (Finset.univ.image z) ∪ Finset.univ.biUnion fun a => (t a).biUnion Expansion.t
  have hi : Nonempty (Index D s) := exists_chart _ hz fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  have hs (a) (b : Expansion M (Y a)) (hb : b ∈ t a) : b.t ⊆ s :=
    fun _ hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨b,hb,hx⟩⟩)
  refine ⟨s,max 1 C,hi,le_max_left ..,?_⟩
  filter_upwards [eventually_all.mpr ht,maximal hh D ψ s,
    eventually_all.mpr (fun a => (eventually_all_finset (t a)).mpr fun b hb =>
      control hh D h b (hs a b hb))] with n ht' hm he
  choose sel hsel using hm
  refine ⟨sel,fun w a i => ?_⟩
  obtain ⟨b,hb,hb'⟩ := ht' a w
  exact (he a b hb _ w (hsel _) i).trans
    (hb'.trans (le_max_of_le_right (hC (Set.mem_range_self _))))

end BoundedRows

section Orders
open Filter Topology Module
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Adelic

variable {K : Type} [Field K] [NumberField K]

def prime {K : Type} [Field K] [NumberField K] (w : FinPlace K) :=
  w.comap (algebraMap ℚ K)

lemma prime_eq (w : FinPlace K) : (prime w).resPrime = w.resPrime :=
  FinPlace.resPrime_comap _ _

lemma below_fin (w : FinPlace K) : below w.place = (prime w).place :=
  Place.comap_fin _ _

lemma sum_le {I : Type} [Fintype I] (w : FinPlace K) (f : I → K) {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, w.abv (f i) ≤ C) :
    w.abv (∑ i, f i) ≤ C := by
  cases isEmpty_or_nonempty I
  · simpa using hc
  exact (w.isNonarchimedean.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ fun i _ => h i)

lemma e_unit (w : FinPlace K) (hp : w.e < w.resPrime.val) : w.abv (w.e : K) = 1 := by
  have he := Short.unit_nat (prime w)
    (Nat.not_dvd_of_pos_of_lt w.e_pos (by rwa [prime_eq]))
  rwa [prime,FinPlace.abv_comap,map_natCast] at he

def ord (w : FinPlace K) (x : K) : ℤ := -(ticks w.place x (step_fin_pos w)).choose

lemma ord_eq (w : FinPlace K) (x : K) :
    Real.log (w.abv x) = -(ord w x : ℝ) * step w.place := by
  rw [ord,Int.cast_neg,neg_neg]
  exact (ticks w.place x (step_fin_pos w)).choose_spec

lemma ord_mul (w : FinPlace K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord w (x*y) = ord w x + ord w y := by
  have he := ord_eq w (x*y)
  rw [map_mul,Real.log_mul (w.abv.pos hx).ne' (w.abv.pos hy).ne',ord_eq,ord_eq,← add_mul,
    ← neg_add] at he
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add]
  exact (neg_inj.mp (mul_right_cancel₀ (step_fin_pos w).ne' he)).symm

lemma ord_unit {w : FinPlace K} {x : K} (h : w.abv x = 1) : ord w x = 0 := by
  have he := ord_eq w x
  rw [h,Real.log_one] at he
  exact Int.cast_eq_zero.mp (neg_eq_zero.mp
    ((mul_eq_zero.mp he.symm).resolve_right (step_fin_pos w).ne'))

/-- Extension of rational orders remembers the full ramification index. -/
lemma ord_rat (w : FinPlace K) (x : ℚ) :
    ord w (algebraMap ℚ K x) = w.e * MovingLine.order (below w.place) x := by
  have hd : step (below w.place) = w.e * step w.place := by
    rw [Stage.arithmetic_step,below,ArithmeticLimit.step_comap,step_fin]
    exact (mul_div_cancel₀ _ (by exact_mod_cast w.e_pos.ne' : (w.e : ℝ) ≠ 0)).symm
  have he := MovingLine.order_eq (below w.place) x
    (hd.symm ▸ mul_pos (Nat.cast_pos.mpr w.e_pos) (step_fin_pos w))
  rw [hd,below,Place.abv_comap,Place.abv_fin,ord_eq,mul_left_comm,← mul_assoc,mul_neg] at he
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,Int.cast_natCast]
  exact neg_inj.mp (mul_right_cancel₀ (step_fin_pos w).ne' he)

lemma e_le_degree (w : FinPlace K) : w.e ≤ finrank ℚ K :=
  (Nat.le_mul_of_pos_right w.e w.f_pos).trans w.place.deg_le_finrank

lemma integral_of_bound {w : FinPlace K} {C : ℝ} {r : ℕ} (hr : finrank ℚ K ≤ r)
    (hp : C ^ r < (w.resPrime.val : ℝ)) {a : K} (ha : w.abv a ≤ C) : w.abv a ≤ 1 := by
  by_contra! h
  have hstep : w.step ≤ w.abv a := by
    have he := (ticks w.place a).le_abs_log (one_pos.trans h) h.ne'
    rw [step_eq_log,Place.abv_fin,abs_of_pos (Real.log_pos h)] at he
    exact (Real.log_le_log_iff w.step_pos (one_pos.trans h)).mp he
  apply hp.not_ge
  rw [← w.step_pow_e]
  exact (pow_le_pow_right₀ w.one_lt_step.le ((e_le_degree w).trans hr)).trans
    (pow_le_pow_left₀ w.step_pos.le (hstep.trans ha) _)

end Orders

end VojtaGVF.Descent
