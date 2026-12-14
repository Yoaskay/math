module

public import VojtaGVF.Patterns
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Intrinsic
open Sequences Global

/-! Intrinsic comparison on a proper scheme at any point over L. -/
section Sections
variable {M I J B C : Type} [Field M] {X Y : Scheme.{0}}
  {π : X ⟶ Sp M} [IsProper π] {A T P : X.Line}
  {a : I → X.Raw} {b : J → X.Raw} {c : B → X.Raw} {d : C → X.Raw}
  {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
  (z : X.pt (L F hh)) [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)

def secHeight (a : I → X.Raw) := degree (RingHom.id _) (z.eval ∘ a)

def secCount (a : I → X.Raw) (b : J → X.Raw) :=
  contact (RingHom.id _) (z.eval ∘ a) (z.eval ∘ b)

def zeros (a : I → X.Raw) : Set X := {x | ¬ ∃ i, IsUnit (a i x)}

omit [Fintype I] in
lemma outside (ha : z.support ∉ zeros a) : z.eval ∘ a ≠ 0 := by
  obtain ⟨i,hi⟩ := not_not.mp ha
  exact fun h => (z.eval_ne_zero_iff (a i)).mpr hi (congrFun h i)

omit [Fintype I] in
lemma pull_height (f : X ⟶ Y) (a : I → Y.Raw) :
    secHeight (f.pt z) a = secHeight z (fun i => f.rawMap (a i)) := by
  have h : (f.pt z).eval ∘ a = z.eval ∘ (fun i => f.rawMap (a i)) :=
    funext fun i => Scheme.pt.eval_pt f z (a i)
  rw [secHeight,secHeight,h]

omit [Fintype I] [Fintype J] in
lemma pull_count (f : X ⟶ Y) (a : I → Y.Raw) (b : J → Y.Raw) :
    secCount (f.pt z) a b = secCount z (fun i => f.rawMap (a i)) (fun j => f.rawMap (b j)) := by
  have h {D : Type} (t : D → Y.Raw) : (f.pt z).eval ∘ t = z.eval ∘ (fun i => f.rawMap (t i)) :=
    funext fun i => Scheme.pt.eval_pt f z (t i)
  rw [secCount,secCount,h a,h b]

lemma multiplication (ha : A.Generates a) (hb : T.Generates b) :
    secHeight z (fun p : I × J => a p.1 * b p.2) = secHeight z a + secHeight z b := by
  have h : z.eval ∘ (fun p : I × J => a p.1 * b p.2) = products (z.eval ∘ a) (z.eval ∘ b) :=
    funext fun p => map_mul _ _ _
  rw [secHeight,h,degree_prod _ (nonzero z ha) (nonzero z hb)]
  rfl

include hm in
theorem sections_le (ha : ∀ i, A.Reg (a i)) (hz : z.support ∉ zeros a) (hb : A.Generates b) :
    secHeight z a ≤ secHeight z b := by
  apply degree_le (RingHom.id (L F hh)) (π.pt z).toRingHom hm (outside z hz) (nonzero z hb)
  intro O ho
  obtain ⟨w,hw⟩ := lift_point (π := π) ho
  exact dom_of_unit w hw ha hb.reg (hb.exists_isUnit _)

include hm in
theorem generators (ha : A.Generates a) (hb : A.Generates b) :
    secHeight z a = secHeight z b := by
  exact (sections_le z hm ha.reg (not_not.mpr (ha.exists_isUnit _)) hb).antisymm
    (sections_le z hm hb.reg (not_not.mpr (hb.exists_isUnit _)) ha)

include hm in
/-- Subtraction of generated bundles is independent of both presentations. -/
theorem difference (ha : A.Generates a) (hb : (A * T).Generates b)
    (hc : P.Generates c) (hd : (P * T).Generates d) :
    secHeight z b - secHeight z a = secHeight z d - secHeight z c := by
  have h := ha.mul hd
  rw [show A * (P * T) = A * T * P by ac_rfl] at h
  have he := generators z hm (hb.mul hc) h
  rw [multiplication z hb hc,multiplication z ha hd,add_comm (secHeight z a)] at he
  exact sub_eq_sub_iff_add_eq_add.mpr he

include hm in
/-- Generator ideals need only have nested supports. -/
theorem support (ha : A.Generates a) (hb : ∀ i, A.Reg (b i)) (hz : z.support ∉ zeros b)
    (hc : T.Generates c) (hd : ∀ i, T.Reg (d i)) (hz' : z.support ∉ zeros d)
    (inc : zeros b ⊆ zeros d) :
    secCount z a b ≤ secCount z c d := by
  apply contact_le (RingHom.id (L F hh)) (π.pt z).toRingHom hm (nonzero z ha) (outside z hz) (nonzero z hc) (outside z hz')
  intro O ho
  obtain ⟨w,hw⟩ := lift_point (π := π) ho
  rw [frame_iff w hw ha hb,frame_iff w hw hc hd]
  exact fun h => inc (a := w.support) h

include hm in
theorem sections_effective (ha : A.Generates a) (hb : ∀ i, A.Reg (b i))
    (hz : z.support ∉ zeros b) :
    Effective (RingHom.id _) (z.eval ∘ a) (z.eval ∘ b) := by
  apply effective (RingHom.id (L F hh)) (π.pt z).toRingHom hm (nonzero z ha) (outside z hz)
  intro O ho
  obtain ⟨w,hw⟩ := lift_point (π := π) ho
  exact dom_of_unit w hw hb ha.reg (ha.exists_isUnit _)

end Sections

/-! A height for every line bundle and the contact bound for Cartier sections. -/
section LineHeight
variable {M I J B C : Type} [Field M] {X Y : Scheme.{0}}
  {π : X ⟶ Sp M} [IsProjective π] {A T P : X.Line}
  {a : I → X.Raw} {b : J → X.Raw} {c : B → X.Raw} {d : C → X.Raw}
  {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
  (z : X.pt (L F hh)) [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)

theorem presentation (π : X ⟶ Sp M) [IsProjective π] (T : X.Line) :
    ∃ (A : X.Line) (I J : Type) (_ : Fintype I) (_ : Fintype J) (a : I → X.Raw)
      (b : J → X.Raw), A.Generates a ∧ (A*T).Generates b := by
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple π
  have := hA.compactSpace
  obtain ⟨n,ha,hb⟩ := (hA.eventually_globallyGenerated.and (hA.eventually_globallyGenerated_mul T)).exists
  obtain ⟨I,_,a,h⟩ := ha.exists_generates
  obtain ⟨J,_,b,h'⟩ := hb.exists_generates
  exact ⟨A^n,I,J,Fintype.ofFinite I,Fintype.ofFinite J,a,b,h,h'⟩

include hm in
theorem exists_height (T : X.Line) :
    ∃ r : ℝ, ∀ {A : X.Line} {I J : Type} [Fintype I] [Fintype J]
      {a : I → X.Raw} {b : J → X.Raw}, A.Generates a → (A*T).Generates b →
        r = secHeight z b - secHeight z a := by
  have := IsProjective.isProper π
  obtain ⟨P,B,C,_,_,c,d,hc,hd⟩ := presentation π T
  exact ⟨_,fun {_ _ _ _ _ _ _} ha hb => difference z hm hc hd ha hb⟩

def lineHeight (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh) (T : X.Line) : ℝ :=
  (exists_height z hm T).choose

include hm in
theorem lineHeight_eq (ha : A.Generates a) (hb : (A * T).Generates b) :
    lineHeight z hm T = secHeight z b - secHeight z a :=
  (exists_height z hm T).choose_spec ha hb

include hm in
theorem add (T P : X.Line) :
    lineHeight z hm (T*P) = lineHeight z hm T + lineHeight z hm P := by
  have := IsProjective.isProper π
  obtain ⟨A,I,J,_,_,a,b,ha,hb⟩ := presentation π T
  obtain ⟨B,U,V,_,_,c,d,hc,hd⟩ := presentation π P
  have h := hb.mul hd
  rw [show A*T*(B*P) = A*B*(T*P) by ac_rfl] at h
  rw [lineHeight_eq z hm (ha.mul hc) h,lineHeight_eq z hm ha hb,lineHeight_eq z hm hc hd,
    multiplication z hb hd,multiplication z ha hc]
  linarith

include hm in
theorem pull {N : Type} [Field N] {ρ : Y ⟶ Sp N} [IsProjective ρ] (f : X ⟶ Y)
    (hn : ∀ r, ((ρ.pt (f.pt z)).toRingHom r).val ∈ small hh) (T : Y.Line) :
    lineHeight z hm (f.lineMap T) = lineHeight (f.pt z) hn T := by
  obtain ⟨A,I,J,_,_,a,b,ha,hb⟩ := presentation ρ T
  have h := hb.pull f
  rw [map_mul] at h
  rw [lineHeight_eq z hm (ha.pull f) h,lineHeight_eq (f.pt z) hn ha hb,pull_height,pull_height]

end LineHeight

/-! The multiplicity bound and independence of the presentation of a zero locus. -/
section Cartier
variable {M I J B C : Type} [Field M] {X Y : Scheme.{0}}
  {π : X ⟶ Sp M} [IsProjective π] {A T P : X.Line}
  {a : I → X.Raw} {b : J → X.Raw} {c : B → X.Raw} {d : C → X.Raw}
  {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
  (z : X.pt (L F hh)) [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)

variable {s : X.Raw}

omit [Fintype I] in
lemma zero_set (ha : A.Generates a) (s : X.Raw) :
    zeros (fun i => a i * s) = {x | ¬ IsUnit (s x)} := by
  ext x
  apply not_congr
  constructor
  · rintro ⟨i,hi⟩
    exact (IsUnit.mul_iff.mp hi).2
  · intro hx
    obtain ⟨i,hi⟩ := ha.exists_isUnit x
    exact ⟨i,hi.mul hx⟩

lemma cancel_scalar (ha : A.Generates a) (hs : IsUnit (s z.support)) :
    secHeight z (fun i => a i * s) = secHeight z a := by
  let c := fun _ : Unit => z.eval s
  let t := z.eval ∘ (fun i => a i * s)
  have ht : t ≠ 0 := outside z (a := fun i => a i * s) (by
    rw [zero_set ha]
    exact not_not.mpr hs)
  have h := tensor hh (z.eval ∘ a) c
  have he : products (z.eval ∘ a) c = t ∘ (Equiv.prodUnique I Unit) := by
    funext p
    exact (map_mul z.eval (a p.1) s).symm
  rw [he,perm,constant hh (z.eval s) ((z.eval_ne_zero_iff s).mpr hs),add_zero,
    of_ne hh ht,of_ne hh (nonzero z ha),WithBot.coe_inj] at h
  exact h

include hm in
/-- A section of T, in particular the canonical section of an effective
Cartier divisor, is counted once. -/
theorem cartier (hs : T.Reg s) (hn : IsUnit (s z.support))
    (ha : A.Generates a) (hb : (A * T).Generates b) :
    0 ≤ secCount z b (fun i => a i * s) ∧
    secCount z b (fun i => a i * s) ≤ lineHeight z hm T := by
  have := IsProjective.isProper π
  have h := sections_effective z hm hb (b := fun i => a i * s)
    (fun i => (ha.reg i).mul hs) (by rw [zero_set ha]; exact not_not.mpr hn)
  rw [lineHeight_eq z hm ha hb,← cancel_scalar z ha hn]
  exact ⟨h.1,h.2.1⟩

include hm in
/-- If two families cut out the same closed set, even with different
orders or embeddings, their normalized truncated counts agree. -/
theorem same_support (ha : A.Generates a) (hb : ∀ i, A.Reg (b i)) (hz : z.support ∉ zeros b)
    (hc : T.Generates c) (hd : ∀ i, T.Reg (d i)) (inc : zeros b = zeros d) :
    secCount z a b = secCount z c d := by
  have := IsProjective.isProper π
  have hz' : z.support ∉ zeros d := inc ▸ hz
  exact (support z hm ha hb hz hc hd hz' inc.le).antisymm
    (support z hm hc hd hz' ha hb hz inc.ge)

include hm in
theorem section_nonneg (hs : T.Reg s) (hn : IsUnit (s z.support)) :
    0 ≤ lineHeight z hm T := by
  obtain ⟨A,I,J,_,_,a,b,ha,hb⟩ := presentation π T
  have h := cartier z hm hs hn ha hb
  exact h.1.trans h.2

end Cartier

/-! Comparison to an ample height, uniformly in the points and evaluation fields. -/
section Ample
variable {M I J B C : Type} [Field M] {X Y : Scheme.{0}}
  {π : X ⟶ Sp M} [IsProjective π] {A T P : X.Line}
  {a : I → X.Raw} {b : J → X.Raw} {c : B → X.Raw} {d : C → X.Raw}
  {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
  (z : X.pt (L F hh)) [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)

include hm

theorem inv (T : X.Line) : lineHeight z hm T⁻¹ = -lineHeight z hm T := by
  have h := add z hm 1 T
  rw [one_mul] at h
  have e := add z hm T T⁻¹
  rw [mul_inv_cancel] at e
  linarith

theorem powers (T : X.Line) (n : ℕ) :
    lineHeight z hm (T ^ n) = n * lineHeight z hm T := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    have h := add z hm 1 T
    rw [one_mul] at h
    linarith
  | succ n ih =>
    rw [pow_succ,add z hm,ih,Nat.cast_succ,add_mul,one_mul]

theorem nonnegative (h : T.GloballyGenerated) : 0 ≤ lineHeight z hm T := by
  obtain ⟨P,hP⟩ := IsProjective.exists_isAmple π
  have := hP.compactSpace
  obtain ⟨I,_,a,ha⟩ := h.exists_generates
  obtain ⟨i,hi⟩ := ha.exists_isUnit z.support
  exact section_nonneg z hm (ha.reg i) hi

theorem ample_nonneg (ha : A.IsAmple) : 0 ≤ lineHeight z hm A := by
  obtain ⟨n,hg,hn⟩ := (ha.eventually_globallyGenerated.and (eventually_gt_atTop 0)).exists
  have h := nonnegative z hm hg
  rw [powers z hm] at h
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast hn : (0 : ℝ) < n)

omit hm in
/-- The integer depends only on A and T. -/
theorem ample_bound (ha : A.IsAmple) (T : X.Line) :
    ∃ n : ℕ, ∀ {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
      {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
      (z : X.pt (L F hh)) (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh),
      |lineHeight z hm T| ≤ n * lineHeight z hm A := by
  obtain ⟨n,h₁,h₂⟩ := ((ha.eventually_globallyGenerated_mul T).and
    (ha.eventually_globallyGenerated_mul T⁻¹)).exists
  refine ⟨n,?_⟩
  intro ι F _ _ u H hh z hm
  have lo := nonnegative z hm h₁
  have hi := nonnegative z hm h₂
  rw [add z hm,powers z hm] at lo
  rw [add z hm,powers z hm,inv z hm] at hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit hm in
/-- Homogeneous coordinates defining a rational map may have common
zeros elsewhere. Only the evaluation point has to lie in the domain. -/
theorem rational_map (ha : A.IsAmple) (hb : ∀ i, T.Reg (a i)) :
    ∃ n : ℕ, ∀ {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
      {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
      (z : X.pt (L F hh)) (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh),
      z.support ∉ zeros a → secHeight z a ≤ n * lineHeight z hm A := by
  have := IsProjective.isProper π
  obtain ⟨n,hn⟩ := ample_bound (π := π) ha T
  refine ⟨n,?_⟩
  intro ι F _ _ u H hh z hm hz
  obtain ⟨P,U,W,_,_,c,d,hc,hd⟩ := presentation π T
  have hz' : z.support ∉ zeros (fun p : U × I => c p.1 * a p.2) := by
    obtain ⟨i,hi⟩ := not_not.mp hz
    obtain ⟨j,hj⟩ := hc.exists_isUnit z.support
    exact not_not.mpr ⟨(j,i),hj.mul hi⟩
  have he := sections_le z hm (a := fun p : U × I => c p.1 * a p.2)
    (fun p => (hc.reg _).mul (hb _)) hz' hd
  have he' : z.eval ∘ (fun p : U × I => c p.1 * a p.2) =
      products (z.eval ∘ c) (z.eval ∘ a) := funext fun p => map_mul z.eval _ _
  rw [secHeight,he',degree_prod _ (nonzero z hc) (outside z hz)] at he
  have hb' := (le_abs_self _).trans (hn z hm)
  rw [lineHeight_eq z hm hc hd] at hb'
  change secHeight z c + secHeight z a ≤ secHeight z d at he
  exact (le_sub_iff_add_le'.mpr he).trans hb'

/-- Vanishing under the ample-twist criterion used in §6. -/
theorem trivial_degree (A T : X.Line)
    (h : ∀ n : ℤ, (A * T ^ n).IsAmple) : lineHeight z hm T = 0 := by
  have hb (n : ℕ) : n * |lineHeight z hm T| ≤ lineHeight z hm A := by
    have h₁ := ample_nonneg z hm (h n)
    have h₂ := ample_nonneg z hm (h (- (n : ℤ)))
    rw [add z hm,zpow_natCast,powers z hm] at h₁
    rw [add z hm,zpow_neg,zpow_natCast,inv z hm,powers z hm] at h₂
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),← abs_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_contra hn
  obtain ⟨n,h'⟩ := exists_nat_gt (lineHeight z hm A / |lineHeight z hm T|)
  exact (not_lt_of_ge (hb n)) ((div_lt_iff₀ (abs_pos.mpr hn)).mp h')

end Ample

/-! The normalized truncated counting function of a closed support. -/
section ClosedSet
variable {M I J B C : Type} [Field M] {X Y : Scheme.{0}}
  {π : X ⟶ Sp M} [IsProjective π] {A T P : X.Line}
  {a : I → X.Raw} {b : J → X.Raw} {c : B → X.Raw} {d : C → X.Raw}
  {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
  (z : X.pt (L F hh)) [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)

/-- Equations in one projective presentation. The denominator family
has no common zero. -/
structure Equations {X : Scheme.{0}} (Z : Set X) where
  T : X.Line
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  a : I → X.Raw
  b : J → X.Raw
  gen : T.Generates a
  reg : ∀ i, T.Reg (b i)
  support : zeros b = Z

attribute [instance] Equations.fi Equations.fj

variable {Z D : Set X}

/-- Used only away from Z and when equations exist. In this case
the set of values in the definition is a singleton. -/
def reduced (Z : Set X) : ℝ :=
  sSup (Set.range (fun e : Equations Z => secCount z e.a e.b))

include hm in
lemma reduced_eq (hz : z.support ∉ Z) (e : Equations Z) :
    reduced z Z = secCount z e.a e.b := by
  have he : Set.range (fun f : Equations Z => secCount z f.a f.b) = {secCount z e.a e.b} := by
    ext x
    constructor
    · rintro ⟨f,rfl⟩
      exact same_support z hm f.gen f.reg (by rwa [f.support]) e.gen e.reg
        (f.support.trans e.support.symm)
    · rintro rfl
      exact ⟨e,rfl⟩
  rw [reduced,he,csSup_singleton]

include hm in
theorem reduced_le (e : Equations Z) (f : Equations D) (hd : z.support ∉ D) (h : Z ⊆ D) :
    reduced z Z ≤ reduced z D := by
  have := IsProjective.isProper π
  have hz : z.support ∉ Z := fun hx => hd (h hx)
  rw [reduced_eq z hm hz e,reduced_eq z hm hd f]
  exact support z hm e.gen e.reg (by rwa [e.support]) f.gen f.reg
    (by rwa [f.support]) (by rwa [e.support,f.support])

def of_section {s : X.Raw} (ha : A.Generates a) (hb : (A * T).Generates b) (hs : T.Reg s)
    (hZ : {x | ¬ IsUnit (s x)} = Z) : Equations Z :=
  ⟨A * T, J, I, b, fun i => a i * s,hb,fun i => (ha.reg i).mul hs,(zero_set ha s).trans hZ⟩

include hm in
theorem reduced_section {s : X.Raw} (hs : T.Reg s)
    (hZ : {x | ¬ IsUnit (s x)} = Z) (hz : z.support ∉ Z) :
    0 ≤ reduced z Z ∧ reduced z Z ≤ lineHeight z hm T := by
  obtain ⟨A,I,J,_,_,a,b,ha,hb⟩ := presentation π T
  have hn : IsUnit (s z.support) := not_not.mp (by rwa [← hZ] at hz)
  rw [reduced_eq z hm hz (of_section ha hb hs hZ)]
  exact cartier z hm hs hn ha hb

def Equations.pull (f : X ⟶ Y) {Z : Set Y} (e : Equations Z) : Equations (f ⁻¹' Z) where
  T := f.lineMap e.T
  I := e.I
  J := e.J
  a i := f.rawMap (e.a i)
  b i := f.rawMap (e.b i)
  gen := e.gen.pull f
  reg i := (e.reg i).pull f
  support := by
    ext x
    conv_rhs => rw [← e.support]
    change (¬ ∃ j, IsUnit (f.rawMap (e.b j) x)) ↔ ¬ ∃ j, IsUnit (e.b j (f x))
    simp only [Scheme.Hom.rawMap_apply,isUnit_map_iff]

include hm in
theorem pull_reduced {N : Type} [Field N] {ρ : Y ⟶ Sp N} [IsProjective ρ] (f : X ⟶ Y)
    (hn : ∀ r, ((ρ.pt (f.pt z)).toRingHom r).val ∈ small hh)
    {Z : Set Y} (e : Equations Z) (hz : (f.pt z).support ∉ Z) :
    reduced z (f ⁻¹' Z) = reduced (f.pt z) Z := by
  have hx : z.support ∉ f ⁻¹' Z := by rwa [Scheme.pt.support_pt] at hz
  rw [reduced_eq z hm hx (e.pull f),reduced_eq (f.pt z) hn hz e,pull_count]
  rfl

end ClosedSet

end VojtaGVF.Intrinsic
