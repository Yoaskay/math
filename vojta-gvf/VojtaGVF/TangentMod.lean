module

public import VojtaGVF.ShortTangent
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.LogFibre
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X} {n : ℕ}

open logCotangent OAI.NumberTheory.Transcendence.Arith

variable {I J : Type} [Fintype I] [Fintype J] {F : Type} [Field F] [NumberField F]
  {a : J → X.Raw} {s : I → (logCotangent π D).Raw} {x : X.pt F}
  {R : ReductionModel π} {w : FinPlace F} {U : Cover π D n} {θ ψ : Tangent π D x}

section TangentMod
omit [NumberField K] in
lemma norm_smul (a : J → X.Raw) (s : I → (logCotangent π D).Raw)
    (x : X.pt F) (v : Place F) (r : F) (l : Tangent π D x) :
    norm a s x v (r • l) = v.abv r * norm a s x v l := by
  let f (i : I) := l (s i x.support)
  have he : peak v (fun i => r * f i) = v.abv r * peak v f := by
    apply le_antisymm
    · refine peak_le (mul_nonneg (v.abv.nonneg _) (peak_nonneg ..)) fun i => ?_
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left (le_peak ..) (v.abv.nonneg _)
    · obtain ⟨i,hi⟩ := largest_eq (fun i : Option I => i.elim 0 (fun j => v.abv (f j)))
      change peak v f = _ at hi
      rw [hi]
      rcases i with _|i
      · rw [Option.elim_none,mul_zero]; exact peak_nonneg ..
      · rw [Option.elim_some,← map_mul]
        exact le_peak v (fun i => r * f i) i
  rw [norm,norm,← mul_div_assoc,← show peak v f = size s x v l from rfl,← he]
  rfl

omit [NumberField K] in
lemma norm_add (w : FinPlace F) (l m : Tangent π D x) :
    norm a s x (.fin w) (l+m) ≤ max (norm a s x (.fin w) l) (norm a s x (.fin w) m) := by
  simp only [norm,max_div_div_right (peak_nonneg ..)]
  apply div_le_div_of_nonneg_right _ (peak_nonneg ..)
  refine peak_le (le_max_of_le_left (peak_nonneg ..)) fun i => ?_
  exact (w.isNonarchimedean _ _).trans
    (max_le_max (le_peak (.fin w) (fun j => l (s j x.support)) i) (le_peak (.fin w) (fun j => m (s j x.support)) i))

/-- The integral tangent lattice, as a module over the valuation ring. -/
def integral (a : J → X.Raw) (s : I → (logCotangent π D).Raw)
    (x : X.pt F) (w : FinPlace F) : Submodule (Tame.integers w) (Tangent π D x) where
  carrier := {l | norm a s x (.fin w) l ≤ 1}
  zero_mem' := by
    have h := norm_smul a s x (.fin w) 0 0
    rw [zero_smul,map_zero,zero_mul] at h
    exact h.le.trans zero_le_one
  add_mem' := fun {l m} hl hm => (norm_add w l m).trans (max_le hl hm)
  smul_mem' := by
    intro r l hl
    change norm a s x (.fin w) (r.val • l) ≤ 1
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg x (.fin w) l)
      ((Tame.mem w _).mp r.2)).trans hl

section
variable (A : Type) [CommRing A] (V : Type) [AddCommGroup V] [Module A V] (p : ℕ)

/-- p T⁰, with p the rational prime below w. -/
def multiples : Submodule A V := LinearMap.range (p • LinearMap.id)

abbrev Modulo := V ⧸ multiples A V p

instance : Module (ZMod p) (Modulo A V p) :=
  AddCommGroup.zmodModule fun q => Submodule.Quotient.induction_on (multiples A V p) q fun l => by
    rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
    exact ⟨l,rfl⟩

end

abbrev TangentMod (a : J → X.Raw) (s : I → (logCotangent π D).Raw)
    (x : X.pt F) (w : FinPlace F) :=
  Modulo (Tame.integers w) (integral a s x w) w.resPrime.val

def reduce (l : integral a s x w) : TangentMod a s x w := Submodule.Quotient.mk l

omit [NumberField K] in
theorem reduce_eq_iff (l m : integral a s x w) :
    reduce l = reduce m ↔ norm a s x (.fin w) (l.val - m.val) ≤ w.abv w.resPrime.val := by
  rw [reduce,reduce,Submodule.Quotient.eq]
  let p := w.resPrime.val
  have hp : 0 < w.abv (p : F) := w.abv.pos (Nat.cast_ne_zero.mpr w.resPrime.property.ne_zero)
  constructor
  · rintro ⟨r,hr⟩
    have he : (p : F) • r.val = l.val - m.val := by
      rw [Nat.cast_smul_eq_nsmul]
      exact congrArg Subtype.val hr
    rw [← he,norm_smul,Place.abv_fin]
    exact mul_le_of_le_one_right hp.le r.2
  · intro h
    let r := (p : F)⁻¹ • (l.val - m.val)
    have hr : r ∈ integral a s x w := by
      change norm a s x (.fin w) r ≤ 1
      dsimp only [r]
      rw [norm_smul,Place.abv_fin,map_inv₀]
      rw [inv_mul_le_iff₀ hp, mul_one]
      exact h
    refine ⟨⟨r,hr⟩, Subtype.ext ?_⟩
    change p • r = l.val - m.val
    rw [← Nat.cast_smul_eq_nsmul F]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr w.resPrime.property.ne_zero) _

omit [NumberField K] in
lemma reduce_smul (c : ZMod w.resPrime.val) (l : integral a s x w) :
    reduce (c.val • l) = c • reduce l := by
  have : NeZero w.resPrime.val := ⟨w.resPrime.property.ne_zero⟩
  rw [reduce,reduce,Submodule.Quotient.mk_smul,← Nat.cast_smul_eq_nsmul (ZMod w.resPrime.val),
    ZMod.natCast_zmod_val]

/-- A choice-free class modulo p. We retain the lift as an existential
witness in order to compare reductions modulo the maximal ideal. -/
def EulerClass (R : ReductionModel π) (D : Set X) (a : J → X.Raw)
    (s : I → (logCotangent π D).Raw) (U : Cover π D n) (x : X.pt F) (w : FinPlace F)
    (q : TangentMod a s x w) :=
  ∃ l : integral a s x w, EulerLift R D a s U x w l.val ∧ reduce l = q

theorem EulerClass.unique {q q' : TangentMod a s x w}
    (h : EulerClass R D a s U x w q) (h' : EulerClass R D a s U x w q') : q = q' := by
  obtain ⟨l,hl,rfl⟩ := h
  obtain ⟨m,hm,rfl⟩ := h'
  obtain ⟨i,_,_,hi,_⟩ := hl.2.2
  exact (reduce_eq_iff ..).mpr (hl.1.unique U hm.1 hi)

theorem unique_class (snc : SNC π D) (hc : Compares R D a s U x (.fin w) 0)
    (h : ∀ i j k, Transition a s x w (U.m i) (U.m j k)) :
    ∃! q, EulerClass R D a s U x w q := by
  obtain ⟨l,hl⟩ := euler_at snc hc h
  let l' : integral a s x w := ⟨l,hl.2.1⟩
  have he : EulerClass R D a s U x w (reduce l') := ⟨l',hl,rfl⟩
  exact ⟨reduce l',he,fun _ h' => h'.unique he⟩

omit [NumberField K] in
lemma congruence_iff (l m : integral a s x w) (c : ZMod w.resPrime.val) :
    reduce l = c • reduce m ↔
      norm a s x (.fin w) (l.val - (c.val : F) • m.val) ≤ w.abv w.resPrime.val := by
  rw [← reduce_smul,reduce_eq_iff,Nat.cast_smul_eq_nsmul]
  rfl

/-- The short-basis congruence in the actual quotient T⁰/pT⁰. A single coefficient in
the prime field is chosen before quantifying over all w above p. -/
def ModGood (R : ReductionModel π) (D : Set X) (a : J → X.Raw)
    (s : I → (logCotangent π D).Raw) (U : Cover π D n) (x : X.pt F) (S : ℕ)
    (b : Basis (Fin n) F (Tangent π D x)) : Prop :=
  ∃ c : Fin n → (p : Nat.Primes) → ZMod p.val,
    ∀ w : FinPlace F, S < w.resPrime.val → w.e < w.resPrime.val ∧
      ∃ q : TangentMod a s x w, EulerClass R D a s U x w q ∧
        ∀ i, ∃ h : (w.resPrime.val : F) • b i ∈ integral a s x w,
          reduce (a := a) (s := s) (x := x) (w := w) ⟨(w.resPrime.val : F) • b i,h⟩ =
            c i w.resPrime • q

variable {S : ℕ} {T : ℝ} {b : Basis (Fin n) F (Tangent π D x)}

theorem short_iff :
    ShortBasis R D a s U x S T b ↔
    (∀ w : NumberField.InfinitePlace F, ∀ i, norm a s x (.inf w) (b i) ≤ Real.exp T) ∧
    (∀ w : FinPlace F, w.resPrime.val ≤ S → ∀ i, b i ∈ integral a s x w) ∧
    ModGood R D a s U x S b := by
  constructor
  · rintro ⟨hi,hs,c,hg⟩
    refine ⟨hi,hs,c,fun w hw => ?_⟩
    obtain ⟨he,l,hl,h⟩ := hg w hw
    let m : integral a s x w := ⟨l,hl.2.1⟩
    refine ⟨he,reduce m,⟨m,hl,rfl⟩,fun i => ⟨(h i).1,?_⟩⟩
    exact (congruence_iff ⟨(w.resPrime.val : F) • b i,(h i).1⟩ m (c i w.resPrime)).mpr (h i).2
  · rintro ⟨hi,hs,c,hg⟩
    refine ⟨hi,hs,c,fun w hw => ?_⟩
    obtain ⟨he,q,⟨m,hm,rfl⟩,h⟩ := hg w hw
    refine ⟨he,m.val,hm,fun i => ?_⟩
    obtain ⟨h₁,h₂⟩ := h i
    let l : integral a s x w := ⟨(w.resPrime.val : F) • b i,h₁⟩
    exact ⟨h₁,(congruence_iff l m (c i w.resPrime)).mp h₂⟩

end TangentMod

section ResidueTangent
variable {t : Fin n → (boundaryLog D).Raw}

omit [NumberField K] in
lemma integral_coord (h : Isometric a s x w t) (l : integral a s x w) (j : Fin n) :
    l.val (test π D (t j) x.support) ∈ Tame.integers w :=
  (Tame.mem w _).mpr (h.integral j _ l.2)

def coeff (h : Isometric a s x w t) (l : integral a s x w) (j : Fin n) :
    Tame.integers w := ⟨_,integral_coord h l j⟩

def modEval (h : Isometric a s x w t) :
    (integral a s x w) →ₗ[Tame.integers w] (Fin n → Tame.ModP w) where
  toFun l j := Tame.reduce w (coeff h l j)
  map_add' l m := by
    funext j
    rw [Pi.add_apply,← map_add]
    rfl
  map_smul' r l := by
    funext j
    rw [Pi.smul_apply,RingHom.id_apply]
    exact (Submodule.Quotient.mk_smul _ r (coeff h l j))

def descendMod {A V W : Type} [CommRing A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (p : ℕ) (f : V →ₗ[A] W) (h : ∀ z : W, p • z = 0) :
    Modulo A V p →ₗ[A] W :=
  (multiples A V p).liftQ f (by
    rintro _ ⟨l,rfl⟩
    change f (p • l) = 0
    rw [map_nsmul,h])

def modCoordinates (h : Isometric a s x w t) :
    TangentMod a s x w →ₗ[Tame.integers w] (Fin n → Tame.ModP w) :=
  descendMod w.resPrime.val (modEval h) (by
    intro l
    ext j
    rw [Pi.smul_apply,← Nat.cast_smul_eq_nsmul (Tame.ModP w),Tame.mod_p,zero_smul]
    rfl)

omit [NumberField K] in
lemma modCoordinates_apply (h : Isometric a s x w t) (l : integral a s x w) (j : Fin n) :
    modCoordinates h (reduce l) j = Tame.reduce w (coeff h l j) := rfl

omit [NumberField K] in
lemma reduce_surj (q : TangentMod a s x w) : ∃ l : integral a s x w, reduce l = q := by
  induction q using Submodule.Quotient.induction_on with
  | _ l => exact ⟨l,rfl⟩

omit [NumberField K] in
lemma modCoordinates_injective (h : Isometric a s x w t) : Function.Injective (modCoordinates h) := by
  intro q q'
  obtain ⟨l,rfl⟩ := reduce_surj q
  obtain ⟨m,rfl⟩ := reduce_surj q'
  intro he
  apply (reduce_eq_iff l m).mpr
  rw [h]
  refine peak_le (w.abv.nonneg _) fun j => ?_
  have hj := congrFun he j
  rw [modCoordinates_apply,modCoordinates_apply,Tame.mod_eq] at hj
  exact hj

omit [NumberField K] in
/-- At a good frame the integral lattice modulo p has all n
coordinates in Oᵥ/p, including its nilpotent directions. -/
theorem modCoordinates_bijective (snc : SNC π D) (hc : ChartAt π D t x.support)
    (h : Isometric a s x w t) : Function.Bijective (modCoordinates h) := by
  refine ⟨modCoordinates_injective h, fun y => ?_⟩
  obtain ⟨b,hb⟩ := hc.basis snc
  choose z hz using fun j => (show Function.Surjective (Tame.reduce w) from
    Ideal.Quotient.mk_surjective) (y j)
  let l := (coordinates x.evalOs b).symm (fun j => (z j).val)
  have he (j) : l (test π D (t j) x.support) = (z j).val := by
    rw [← hb]
    exact coordinates_symm ..
  have hl : l ∈ integral a s x w := by
    change norm a s x (.fin w) l ≤ 1
    rw [h]
    refine peak_le zero_le_one fun j => ?_
    rw [frame,he, Place.abv_fin]
    exact (Tame.mem w _).mp (z j).2
  let r : integral a s x w := ⟨l,hl⟩
  refine ⟨reduce r,funext fun j => ?_⟩
  rw [modCoordinates_apply, show coeff h r j = z j from Subtype.ext (he j), hz]

/-- Euler coordinates modulo p itself in every integral frame of the cover. -/
theorem EulerClass.coordinates {q : TangentMod a s x w}
    (hq : EulerClass R D a s U x w q) (hw : w.e < w.resPrime.val)
    {i : U.A} (hi : Isometric a s x w (U.m i)) (j : Fin n) :
    modCoordinates hi q j = Tame.log w hw (x.eval (raw (U.m i j))) := by
  obtain ⟨l,hl,rfl⟩ := hq
  rw [modCoordinates_apply,← Tame.reduce_lift, Tame.mod_eq]
  exact hl.1 i j (hi.integral j)

open IsLocalRing

/-- Passage to the maximal ideal. -/
def residueMap (w : FinPlace F) :
    Tame.ModP w →+* ResidueField (Tame.integers w) :=
  Ideal.Quotient.lift _ (IsLocalRing.residue (Tame.integers w)) (by
    intro y hy
    rw [Tame.small]
    exact ((Tame.mod_iff w _).mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hy)).trans_lt
      w.abv_resPrime_lt_one)

lemma residueMap_apply (w : FinPlace F) (y : Tame.integers w) :
    residueMap w (Tame.reduce w y) = IsLocalRing.residue (Tame.integers w) y := rfl

/-- Equation (7.2), one coordinate at a time. -/
theorem EulerClass.orders {q : TangentMod a s x w}
    (hq : EulerClass R D a s U x w q) (hw : w.e < w.resPrime.val)
    {i : U.A} (hi : Isometric a s x w (U.m i)) (j : Fin n) :
    (w.e : ResidueField (Tame.integers w)) * residueMap w (modCoordinates hi q j) =
      (Descent.ord w (x.eval (raw (U.m i j))) : ResidueField (Tame.integers w)) := by
  obtain ⟨l,hl,rfl⟩ := hq
  rw [modCoordinates_apply,residueMap_apply,← map_natCast (IsLocalRing.residue (Tame.integers w)),
    ← map_mul,← map_intCast (IsLocalRing.residue (Tame.integers w)),← sub_eq_zero,
    ← map_sub,Tame.small]
  exact hl.reduction hw (hi.integral j)

open Descent ArithmeticJacobian

lemma positive_order (w : FinPlace F) {y : F} (hy : y ≠ 0) :
    0 < ord w y ↔ w.abv y < 1 := by
  rw [← Real.log_neg_iff (w.abv.pos hy),ord_eq, neg_mul,neg_lt_zero,
    mul_pos_iff_of_pos_right (step_fin_pos w),Int.cast_pos]

theorem Good.contact (hc : Good R D t x w) (ht : ChartAt π D t x.support)
    (hD : IsClosed D) (hx : x.support ∉ D) :
    R.contact D x w ↔ ∃ j, 0 < ord w (x.eval (raw (t j))) :=
  hc.2.trans (exists_congr fun j =>
    (positive_order w ((ht.chart.isUnit_off hD hx j).map x.evalOs).ne_zero).symm)

/-- A reduction can vanish even at a point meeting the boundary, if
all its orders are multiples of the residue characteristic. -/
theorem EulerClass.vanishes_iff {q : TangentMod a s x w}
    (hq : EulerClass R D a s U x w q) (hw : w.e < w.resPrime.val)
    {i : U.A} (hi : Isometric a s x w (U.m i)) (j : Fin n) :
    residueMap w (modCoordinates hi q j) = 0 ↔
      (w.resPrime.val : ℤ) ∣ ord w (x.eval (raw (U.m i j))) := by
  have he : (w.e : ResidueField (Tame.integers w)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ w.resPrime.val]
    exact Nat.not_dvd_of_pos_of_lt w.e_pos hw
  rw [← CharP.intCast_eq_zero_iff (ResidueField (Tame.integers w)) w.resPrime.val,
    ← hq.orders hw hi, mul_eq_zero,or_iff_right he]

/-- The image in the ordinary tangent space is zero modulo the maximal
ideal. The ordinary coordinate differential is z·dlog z. -/
theorem EulerClass.ordinary_zero {q : TangentMod a s x w}
    (hq : EulerClass R D a s U x w q) (hw : w.e < w.resPrime.val)
    {i : U.A} (hi : Isometric a s x w (U.m i)) (hg : Good R D (U.m i) x w) (j : Fin n) :
    IsLocalRing.residue (Tame.integers w)
      ⟨x.eval (raw (U.m i j)),(Tame.mem w _).mpr (hg.1 j)⟩ *
      residueMap w (modCoordinates hi q j) = 0 := by
  rcases (hg.1 j).eq_or_lt with h|h
  · exact mul_eq_zero_of_right _ ((hq.vanishes_iff hw hi j).mpr (by rw [ord_unit h]; simp))
  · apply mul_eq_zero_of_left
    exact (Tame.small w ⟨x.eval (raw (U.m i j)),(Tame.mem w _).mpr (hg.1 j)⟩).mpr h

/-- Off the boundary we obtain vanishing modulo p itself when e = 1.
For e > 1 only a statement modulo the maximal ideal is automatic. -/
theorem EulerClass.unramified {q : TangentMod a s x w}
    (hq : EulerClass R D a s U x w q) (he : w.e = 1) (hn : ¬R.contact D x w) : q = 0 := by
  obtain ⟨l,hl,rfl⟩ := hq
  obtain ⟨i,_,hg,hi,_⟩ := hl.2.2
  apply (modCoordinates_injective hi)
  rw [map_zero]
  funext j
  have hu : w.abv (x.eval (raw (U.m i j))) = 1 :=
    (hg.1 j).eq_or_lt.resolve_right (fun h => hn (hg.2.mpr ⟨j,h⟩))
  have hw : w.e < w.resPrime.val := he.trans_lt w.resPrime.property.one_lt
  have hv := hl.reduction hw (hi.integral j)
  rw [he,Nat.cast_one,one_mul,ord_unit hu,Int.cast_zero,sub_zero] at hv
  rw [modCoordinates_apply,Pi.zero_apply,Tame.mod_iff]
  have hb := (Tame.divides w _ _).mp ((Tame.parameter_dvd w (coeff hi l j)).mpr
    ((Tame.small w _).mpr hv))
  have hp := Tame.ramified w
  rw [he,pow_one] at hp
  exact hb.trans_eq hp

end ResidueTangent

end VojtaGVF.LogFibre
