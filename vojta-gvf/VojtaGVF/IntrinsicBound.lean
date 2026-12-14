module

public import VojtaGVF.LineHeight
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry

/-! Truncated counts before taking the limit. -/
section StageCount
open Filter Topology Function Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace VojtaGVF.Stage
open Joint Projective Global

variable {I J B C K : Type} [Field K] [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  {a : I → K} {b : J → K} {c : B → K} {d : C → K}

lemma max_mul (f : AbsoluteValue K ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    logMax f (products a b) = logMax f a + logMax f b := by
  have : Nonempty I := (Function.ne_iff.mp ha).nonempty
  have : Nonempty J := (Function.ne_iff.mp hb).nonempty
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => f (a i))
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j => f (b j))
  have eq : normMax f (products a b) = normMax f a * normMax f b := by
    refine le_antisymm (ciSup_le fun p => ?_) ?_
    · rw [products,map_mul]
      exact mul_le_mul (upper f a _) (upper f b _) (f.nonneg _) (pos f ha).le
    · have h := upper f (products a b) (i,j)
      rw [products,map_mul,hi,hj] at h
      exact h
  change Real.log (normMax f _) = _
  rw [eq,Real.log_mul (pos f ha).ne' (pos f hb).ne']
  rfl

variable [NumberField K]

def localCount (a : I → K) (b : J → K) (w : Place K) :=
  once w (logMax w.abv a - logMax w.abv b)

def total (a : I → K) (b : J → K) :=
  ∑ᶠ w : Place K, w.weight * localCount a b w

lemma finite (a : I → K) (b : J → K) : HasFiniteSupport (localCount a b) := by
  refine eventually_cofinite.mp ?_
  filter_upwards [log_finite a,log_finite b] with w ha hb
  simp [localCount,ha,hb,once]

lemma union (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    total (products a c) (products b d) ≤ total a b + total c d := by
  have hs : HasFiniteSupport (fun w : Place K => w.weight * localCount a b w) := (finite a b).mul_right (fun w => w.weight)
  have ht : HasFiniteSupport (fun w : Place K => w.weight * localCount c d w) := (finite c d).mul_right (fun w => w.weight)
  unfold total
  rw [← finsum_add_distrib hs ht]
  apply finsum_le_finsum ((finite _ _).mul_right _) (hs.add ht)
  intro w
  simp only [Pi.mul_apply,Pi.add_apply,← mul_add]
  apply mul_le_mul_of_nonneg_left _ w.weight_pos.le
  unfold localCount
  rw [max_mul _ ha hc,max_mul _ hb hd]
  unfold once
  split_ifs <;> linarith [step_nonneg w]

end VojtaGVF.Stage

end StageCount

/-! Finite unions of supports, without corrections at intersections. -/
section Union
open scoped Classical
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence
namespace VojtaGVF.Intrinsic
open Sequences Global

variable {M I J B C : Type} [Field M] {X Y : Scheme.{0}}
  {π : X ⟶ Sp M} [IsProjective π] {A T P : X.Line}
  {a : I → X.Raw} {b : J → X.Raw} {c : B → X.Raw} {d : C → X.Raw}
  {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
  (z : X.pt (L F hh)) [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)

variable {D Z : Set X}

def Equations.union (e : Equations D) (f : Equations Z) : Equations (D ∪ Z) where
  T := e.T * f.T
  I := e.I × f.I
  J := e.J × f.J
  a p := e.a p.1 * f.a p.2
  b p := e.b p.1 * f.b p.2
  gen := e.gen.mul f.gen
  reg p := (e.reg p.1).mul (f.reg p.2)
  support := by
    ext x
    have he : x ∈ D ↔ ¬ ∃ i, IsUnit (e.b i x) := (Set.ext_iff.mp e.support x).symm
    have hf : x ∈ Z ↔ ¬ ∃ j, IsUnit (f.b j x) := (Set.ext_iff.mp f.support x).symm
    rw [Set.mem_union,he,hf,← not_and_or]
    refine not_congr ⟨?_,?_⟩
    · rintro ⟨⟨i,j⟩,h⟩
      obtain ⟨hi,hj⟩ := IsUnit.mul_iff.mp h
      exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      exact ⟨(i,j),hi.mul hj⟩

include hm in
theorem count_limit (e : Equations D) (hz : z.support ∉ D)
    {x : ∀ n, e.I → F n} {y : ∀ n, e.J → F n}
    (hx : ∀ i, Ultrafield.mk (fun n => x n i) = (z.eval (e.a i)).val)
    (hy : ∀ j, Ultrafield.mk (fun n => y n j) = (z.eval (e.b j)).val) :
    Tendsto (fun n => Stage.total (x n) (y n) / H n) u (𝓝 (reduced z D)) := by
  have := IsProjective.isProper π
  rw [reduced_eq z hm hz e]
  have h := sections_effective z hm e.gen e.reg (by rwa [e.support])
  exact (h.2.2 (fun i n => x n i) (fun j n => y n j) hx hy).1

omit [Fintype I] [Fintype J] in
lemma product_rep (a : I → X.Raw) (b : J → X.Raw) (p : I × J) :
    Ultrafield.mk (fun n => products (atStage hh (z.eval ∘ a) n) (atStage hh (z.eval ∘ b) n) p) =
      (z.eval (a p.1 * b p.2)).val := by
  rw [map_mul]
  change Ultrafield.mk ((z.eval (a p.1)).val.rep * (z.eval (b p.2)).val.rep) = _
  rw [map_mul,Ultrafield.mk_rep,Ultrafield.mk_rep]
  rfl

include hm in
theorem union (e : Equations D) (f : Equations Z) (hz : z.support ∉ D ∪ Z) :
    reduced z (D ∪ Z) ≤ reduced z D + reduced z Z := by
  have h₁ : z.support ∉ D := fun h => hz (.inl h)
  have h₂ : z.support ∉ Z := fun h => hz (.inr h)
  let s {U : Type} (a : U → X.Raw) := atStage hh (z.eval ∘ a)
  have l₁ := count_limit z hm e h₁ (x := s e.a) (y := s e.b)
    (fun _ => Ultrafield.mk_rep _) (fun _ => Ultrafield.mk_rep _)
  have l₂ := count_limit z hm f h₂ (x := s f.a) (y := s f.b)
    (fun _ => Ultrafield.mk_rep _) (fun _ => Ultrafield.mk_rep _)
  have l₃ := count_limit z hm (e.union f) hz
    (x := fun i => products (s e.a i) (s f.a i)) (y := fun i => products (s e.b i) (s f.b i))
    (product_rep z e.a f.a) (product_rep z e.b f.b)
  refine le_of_tendsto_of_tendsto l₃ (l₁.add l₂) ?_
  filter_upwards [hh.eventually (eventually_ge_atTop 0),eventually_nonzero hh (nonzero z e.gen),
    eventually_nonzero hh (outside z (a := e.b) (by rwa [e.support])),
    eventually_nonzero hh (nonzero z f.gen),
    eventually_nonzero hh (outside z (a := f.b) (by rwa [f.support]))] with i hi ha hb hc hd
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (Stage.union ha hb hc hd) hi

include hm in
theorem empty : Nonempty (Equations (∅ : Set X)) ∧ reduced z ∅ = 0 := by
  have := IsProjective.isProper π
  obtain ⟨A,I,J,_,_,a,_,ha,_⟩ := presentation π 1
  have he : zeros a = ∅ := Set.eq_empty_of_forall_notMem fun x => not_not.mpr (ha.exists_isUnit x)
  let e : Equations (∅ : Set X) := ⟨A,I,I,a,a,ha,ha.reg,he⟩
  refine ⟨⟨e⟩,?_⟩
  rw [reduced_eq z hm (Set.notMem_empty _) e]
  have h := sections_effective z hm ha ha.reg (by rw [he]; exact Set.notMem_empty _)
  exact (h.2.1.trans_eq (sub_self _)).antisymm h.1

include hm in
omit [Fintype I] in
theorem finite_union (s : Finset I) (D : I → Set X)
    (eqs : ∀ i ∈ s, Nonempty (Equations (D i))) (hz : z.support ∉ ⋃ i ∈ s, D i) :
    Nonempty (Equations (⋃ i ∈ s, D i)) ∧
      reduced z (⋃ i ∈ s, D i) ≤ ∑ i ∈ s, reduced z (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (show Nonempty (Equations (∅ : Set X)) ∧ reduced z ∅ ≤ 0 from
      ⟨(empty z hm).1,(empty z hm).2.le⟩)
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert] at hz ⊢
    obtain ⟨e⟩ := eqs i (Finset.mem_insert_self ..)
    obtain ⟨⟨f⟩,h⟩ := ih (fun j hj => eqs j (Finset.mem_insert_of_mem hj))
      (fun h => hz (.inr h))
    rw [Finset.sum_insert hi]
    exact ⟨⟨e.union f⟩,(union z hm e f hz).trans (add_le_add le_rfl h)⟩

end VojtaGVF.Intrinsic

end Union

section IntrinsicBound
open Filter Topology CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
namespace VojtaGVF.SmallField
open Adelic Sequences Intrinsic Global

variable {M : Type} [Field M] [CharZero M] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp M} [IsProjective π] {D : Set X}
  {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  (z : X.pt (L (Adelic.Rational ι) hh)) (hz : z.support = genericPoint X)
  (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)

lemma eval_atGen (s : X.Raw) : evaluation hh z hz (X.atGen s) = (z.eval s).val := by
  have h := Scheme.pt.eval_map X.ptFn (z.evalFn hz) s
  rw [z.map_evalFn,X.eval_ptFn] at h
  exact congrArg Subtype.val h.symm

include hz in
/-- §5, including the case in which the small field is uncountable.
Neither generators nor local descriptions occur among the hypotheses. -/
theorem logarithmic (snc : SNC π D) :
    lineHeight z hm (logCanonical π D) ≤ reduced z D := by
  have hm' : ∀ m, evaluation hh z hz (π.spFn m) ∈ k hh := by
    intro m
    rw [π.spFn_apply,eval_atGen,π.eval_spCoord]
    exact hm m
  obtain ⟨A,I,J,B,_,_,_,a,b,d,ha,hb,hd,h⟩ := projective hh z hz snc hm'
  have hz' : z.support ∉ D := hz.symm ▸ ArithmeticJacobian.Bridge.generic_avoid snc.isClosed
    (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  have eq : {x | ¬ IsUnit (boundarySection D x)} = D := by
    ext x
    exact (not_congr (isUnit_boundarySection snc.isClosed snc.isCartier)).trans not_not
  have hA : (A / boundaryLine D * boundaryLine D).Generates a := by rwa [div_mul_cancel]
  let e := of_section hd hA (cuts_boundary snc.isCartier).reg eq
  let p (s : X.Raw) := (z.eval s).val.rep
  have he (s : X.Raw) : Ultrafield.mk (p s) = evaluation hh z hz (X.atGen s) :=
    (Ultrafield.mk_rep _).trans (eval_atGen hh z hz _).symm
  obtain ⟨t,n,ht,hn,hle⟩ := h (p ∘ a) (p ∘ b) (p ∘ a) (p ∘ e.b)
    (fun i => he _) (fun i => he _) (fun i => he _) (fun i => he _)
  have et : secHeight z b - secHeight z a = t := tendsto_nhds_unique
    (((raw_limit hh (z.eval ∘ b)).sub (raw_limit hh (z.eval ∘ a))).congr
      (fun i => (sub_div ..).symm)) ht
  have en : secCount z e.a e.b = n := hn.limUnder_eq
  rwa [lineHeight_eq z hm ha hb, reduced_eq z hm hz' e,et,en]

omit [IsIntegral X] [IsProjective π] in
lemma constants [Algebra.IsAlgebraic ℚ M]
    {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (π : X ⟶ Sp M) (z : X.pt (L F hh)) (r : M) : ((π.pt z).toRingHom r).val ∈ small hh := by
  let g := ((Ultrafield.bddHeight hh).subtype.comp (π.pt z).toRingHom).toRatAlgHom
  exact small_relativelyClosed hh
    (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) r).algHom g).tower_top _)

include hz in
/-- Theorem 5.3. The base field in particular may be ℚ, without any
extra relative genericity over the small field. -/
theorem rational_base [Algebra.IsAlgebraic ℚ M] (snc : SNC π D) :
    lineHeight z (constants hh π z) (logCanonical π D) ≤ reduced z D :=
  logarithmic hh z hz (constants hh π z) snc

end VojtaGVF.SmallField

end IntrinsicBound

/-! Extending the evaluation fields. The uniform error is bounded by the log root discriminant. -/
section FieldChange
open Filter Topology Function Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace VojtaGVF.Stage
open Joint Projective Global Adelic

variable {I J B C K : Type} [Field K] [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  [NumberField K]

omit [Fintype I] [Fintype J] in
lemma change_local (w : Place K) (a : I → ℚ) (b : J → ℚ) :
    let f := algebraMap ℚ K
    localCount (f ∘ a) (f ∘ b) w ≤ localCount a b (w.comap f) ∧
      localCount a b (w.comap f) ≤ localCount (f ∘ a) (f ∘ b) w + ram w := by
  have he : ArithmeticLimit.step w = ram w + step w := by
    cases w with
    | inf v => exact (add_zero _).symm
    | fin v => exact (ram_add_step v).symm
  have hx {U : Type} (x : U → ℚ) : logMax w.abv (algebraMap ℚ K ∘ x) =
      logMax (w.comap (algebraMap ℚ K)).abv x := by
    simp only [logMax,Function.comp_apply,Place.abv_comap]
  dsimp only
  rw [localCount,localCount,hx a,hx b]
  simp only [once,arithmetic_step,ArithmeticLimit.step_comap,he]
  split_ifs <;> constructor <;> linarith [ram_nonneg w]

variable (K) in
theorem change_total (a : I → ℚ) (b : J → ℚ) :
    let f := algebraMap ℚ K
    total (f ∘ a) (f ∘ b) ≤ total a b ∧
    total a b ≤ total (f ∘ a) (f ∘ b) + Real.log |NumberField.discr K| / finrank ℚ K := by
  let f := algebraMap ℚ K
  have h : HasFiniteSupport (fun w : Place K => w.weight * localCount a b (w.comap f)) :=
    (Place.hasFiniteSupport_comap f (finite a b)).mul_right _
  have g : HasFiniteSupport (fun w : Place K => w.weight * localCount (f ∘ a) (f ∘ b) w) :=
    (finite _ _).mul_right _
  have q : HasFiniteSupport (fun w : Place K => w.weight * ram w) := finiteSupport_ram.mul_right _
  dsimp only [total]
  rw [← Place.weighted_comap f (finite a b)]
  constructor
  · exact finsum_le_finsum g h fun w =>
      mul_le_mul_of_nonneg_left (change_local w a b).1 w.weight_pos.le
  · apply le_trans _ (add_le_add le_rfl ram_sum_le)
    rw [← finsum_add_distrib g q]
    refine finsum_le_finsum h (g.add q) fun w => ?_
    simp only [← mul_add]
    exact mul_le_mul_of_nonneg_left (change_local w a b).2 w.weight_pos.le

end VojtaGVF.Stage

namespace VojtaGVF.Intrinsic
open Global Adelic

variable {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  (K : Type) [Field K] [NumberField K]

def extend : L (Rational ι) hh →+* L (fun _ => K) hh := by
  let g := Ultrafield.map (u := u) (F := Rational ι) (G := fun _ => K) (fun _ => algebraMap ℚ K)
  refine (g.comp (Ultrafield.bddHeight hh).subtype).codRestrict _ fun x => ?_
  change g x.val ∈ _
  rw [← Ultrafield.mk_rep x.val,Ultrafield.map_mk]
  obtain ⟨C,hC⟩ := Ultrafield.mem_bddHeight.mp x.property
  refine Ultrafield.mk_mem_bddHeight.mpr ⟨C,hC.mono fun i hi => ?_⟩
  rw [height_map]
  exact hi

lemma extend_mk (x : L (Rational ι) hh) :
    Ultrafield.mk (fun i => algebraMap ℚ K (x.val.rep i)) = (extend hh K x).val := by
  change _ = Ultrafield.map (u := u) (F := Rational ι) (G := fun _ => K)
    (fun _ => algebraMap ℚ K) x.val
  rw [← Ultrafield.mk_rep x.val,Ultrafield.map_mk,Ultrafield.mk_rep]

end VojtaGVF.Intrinsic

end FieldChange
