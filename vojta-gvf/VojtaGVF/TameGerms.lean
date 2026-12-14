module

public import VojtaGVF.TameSymbol
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import all OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.IndependentReductions
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Tame

section FiniteHull
open Filter Topology Module Polynomial IntermediateField
variable {ι : Type} {F G : ι → Type} [∀ n, Field (F n)] [∀ n, Field (G n)]
  {u : Ultrafilter ι}

local notation "U" => Ultrafield u F
local notation "V" => Ultrafield u G
local notation "m" => Ultrafield.mk (u := u) (F := F)
local notation "nmk" => Ultrafield.mk (u := u) (F := G)

variable {A : Type} [Field A] [Algebra (Ultrafield u F) A]
  [Algebra.IsAlgebraic (Ultrafield u F) A]
  [∀ i, Algebra (F i) (G i)] [∀ i, Algebra.IsAlgebraic (F i) (G i)]
  (φ : A →+* Ultrafield u G)
  (h : ∀ x, φ (algebraMap (Ultrafield u F) A x) = (Ultrafield.map (fun i => algebraMap (F i) (G i))) x)

def hull (s : Finset A) (i : ι) : IntermediateField (F i) (G i) :=
  IntermediateField.adjoin (F i) ((fun x => (φ x).rep i) '' (s : Set A))

omit [Algebra (Ultrafield u F) A] [Algebra.IsAlgebraic (Ultrafield u F) A] in
lemma hull_finite (s : Finset A) (i : ι) : FiniteDimensional (F i) (hull (F := F) φ s i) := by
  have := (s.finite_toSet.image (fun x => (φ x).rep i)).to_subtype
  exact finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

include h

/-- An element algebraic over the field of germs is represented by a
family with bounded relative degree. -/
lemma degree (x : A) : ∃ c : ℕ, ∀ᶠ i in u,
    finrank (F i) (F i)⟮(φ x).rep i⟯ ≤ c := by
  let j := RingHom.pi fun i => (algebraMap (F i) (G i)).comp (Pi.evalRingHom F i)
  have hc : (nmk).comp j = (φ.comp (algebraMap U A)).comp (m) := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,h,Ultrafield.map_mk]
    rfl
  obtain ⟨P,hP,he⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := U) x).isIntegral
  have hl : P ∈ Polynomial.lifts (m) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun _ => Ultrafield.mk_surjective _
  obtain ⟨Q,rfl,_,hQ⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  have hz : nmk ((Q.map j).eval (φ x).rep) = 0 := by
    rw [← eval_map_apply,Polynomial.map_map,hc,← Polynomial.map_map,← Polynomial.map_map,
      Ultrafield.mk_rep,eval_map_apply,eval_map,he,map_zero]
  refine ⟨Q.natDegree,?_⟩
  filter_upwards [Ultrafield.mk_eq_zero.mp hz] with i hi
  have he' : aeval ((φ x).rep i) (Q.map (Pi.evalRingHom F i)) = 0 := by
    have e : (Pi.evalRingHom G i).comp j =
        (algebraMap (F i) (G i)).comp (Pi.evalRingHom F i) := rfl
    have eq := eval_map_apply (p := Q.map j) (Pi.evalRingHom G i) (φ x).rep
    rw [Polynomial.map_map,e,← Polynomial.map_map,eval_map,← aeval_def] at eq
    exact eq.trans hi
  rw [IntermediateField.adjoin.finrank
    (Algebra.IsAlgebraic.isAlgebraic ((φ x).rep i)).isIntegral]
  exact (natDegree_le_natDegree (minpoly.min _ _ (hQ.map _) he')).trans natDegree_map_le

lemma hull_degree (s : Finset A) : ∃ c : ℕ, ∀ᶠ i in u, finrank (F i) (hull (F := F) φ s i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,.of_forall fun i => by
      rw [hull,Finset.coe_empty,Set.image_empty,IntermediateField.adjoin_empty,
        IntermediateField.finrank_bot]⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha⟩ := degree φ h x
    obtain ⟨b,hb⟩ := ih
    refine ⟨a*b,?_⟩
    filter_upwards [ha,hb] with i ha hb
    have he : hull (F := F) φ (insert x s) i = (F i)⟮(φ x).rep i⟯ ⊔ hull (F := F) φ s i := by
      rw [hull,hull,← IntermediateField.adjoin_union,Finset.coe_insert,Set.image_insert_eq,
        Set.singleton_union]
    rw [he]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ha hb)

end FiniteHull

section Flags
open Filter Topology Module IntermediateField
variable {ι : Type} {F G : ι → Type} [∀ n, Field (F n)] [∀ n, Field (G n)]
  {u : Ultrafilter ι}

local notation "U" => Ultrafield u F
local notation "V" => Ultrafield u G
local notation "m" => Ultrafield.mk (u := u) (F := F)
local notation "nmk" => Ultrafield.mk (u := u) (F := G)

variable {A : Type}

abbrev Flags (A ι : Type) := Finset A × ι

def flags (A : Type) (u : Ultrafilter ι) : Ultrafilter (Flags A ι) :=
  (Ultrafilter.of (atTop : Filter (Finset A))).bind fun s => u.map (Prod.mk s)

lemma cofinally {P : Flags A ι → Prop} (h : ∀ᶠ s in atTop, ∀ᶠ i in u, P (s,i)) :
    ∀ᶠ z in flags A u, P z := by
  change ∀ᶠ z in ((Ultrafilter.of (atTop : Filter (Finset A))) : Filter (Finset A)).bind
    (fun s => (u : Filter ι).map (Prod.mk s)), P z
  exact eventually_bind.mpr (h.filter_mono (Ultrafilter.of_le _))

lemma projects : Tendsto (fun z : Flags A ι => z.2) (flags A u) u :=
  tendsto_def.mpr fun _ hs => cofinally (.of_forall fun _ => hs)

variable [Field A] [∀ i, Algebra (F i) (G i)]
  (φ : A →+* Ultrafield u G)

abbrev Layer (F : ι → Type) [∀ i, Field (F i)] [∀ i, Algebra (F i) (G i)] (z : Flags A ι) :=
  ↥(hull (F := F) φ z.1 z.2)

local notation "idx" => Flags A ι
local notation "v" => flags A u

variable [Algebra (Ultrafield u F) A]
  (h : ∀ x, φ (algebraMap (Ultrafield u F) A x) =
      (Ultrafield.map (fun i => algebraMap (F i) (G i))) x)

include h in
/-- Realize the algebraic closure in a second field of germs. Each
stage contains only finitely many of the requested generators. -/
theorem realize : ∃ g : A →+* Ultrafield (v) (Layer φ F), ∀ X : ∀ i, F i,
    g (algebraMap U A (m X)) =
      Ultrafield.mk (fun z : idx => algebraMap (F z.2) (Layer φ F z) (X z.2)) := by
  classical
  let L (z : idx) := hull (F := F) φ z.1 z.2
  let j (z : idx) : Layer φ F z →+* G z.2 := (L z).val.toRingHom
  let J := Ultrafield.map (u := v) j
  let b := (Ultrafield.reindex _ (projects (A := A))).comp φ
  have hex (x : A) : ∃ y : Ultrafield (v) (Layer φ F), J y = b x := by
    have incl (z : idx) (hz : x ∈ z.1) : (φ x).rep z.2 ∈ L z :=
      subset_adjoin _ _ ⟨x,hz,rfl⟩
    let Y (z : idx) : Layer φ F z := if hx : x ∈ z.1 then ⟨_,incl z hx⟩ else 0
    refine ⟨Ultrafield.mk Y,?_⟩
    rw [show J = Ultrafield.map j from rfl,Ultrafield.map_mk,RingHom.comp_apply]
    conv_rhs => rw [← Ultrafield.mk_rep (φ x),Ultrafield.reindex_mk]
    apply Ultrafield.mk_eq_mk.mpr
    apply cofinally
    filter_upwards [eventually_ge_atTop ({x} : Finset A)] with s hs
    refine .of_forall fun i => ?_
    have hx : x ∈ s := hs (Finset.mem_singleton_self _)
    simp only [Y,hx,↓reduceDIte]
    rfl
  choose k hk using hex
  let g : A →+* Ultrafield (v) (Layer φ F) := {
    toFun := k
    map_one' := J.injective (by rw [hk,map_one,map_one])
    map_zero' := J.injective (by rw [hk,map_zero,map_zero])
    map_add' x y := J.injective (by rw [hk,map_add,map_add,hk,hk])
    map_mul' x y := J.injective (by rw [hk,map_mul,map_mul,hk,hk]) }
  refine ⟨g,fun X => J.injective ?_⟩
  rw [show J (g _) = _ from hk _,RingHom.comp_apply,h,Ultrafield.map_mk,Ultrafield.reindex_mk,
    show J = Ultrafield.map j from rfl,Ultrafield.map_mk]
  rfl

end Flags

section TameTower
open Filter Topology Module IntermediateField
private lemma extend_place {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : K →+* L) (w : FinPlace K) : ∃ v : FinPlace L, v.comap i = w := by
  obtain ⟨v,hv⟩ := Place.comap_surjective i w.place
  cases v with
  | inf v => rw [Place.comap_inf,FinPlace.place_eq] at hv; contradiction
  | fin v => rw [Place.comap_fin] at hv; exact ⟨v,Place.fin_injective hv⟩

variable {ι : Type} {F : ι → Type} [∀ n, Field (F n)] [∀ n, NumberField (F n)]
  {u : Ultrafilter ι} {b : ℕ} (hd : ∀ i, finrank ℚ (F i) ≤ b)
  (w : ∀ n, FinPlace (F n)) (hp : Tendsto (fun i => ((w i).resPrime.val : ℝ)) u atTop)

local notation "U" => Ultrafield u F
local notation "m" => Ultrafield.mk (u := u) (F := F)

include hd hp in
/-- Algebraic extensions of the germ field admit representatives in a
family of tame extensions. The finite set of required elements is fixed
before passing to sufficiently large residue characteristics. -/
theorem refine_fields (A : Type) [Field A] [Algebra U A] [Algebra.IsAlgebraic U A] :
    ∃ (L : Flags A ι → Type) (_ : ∀ z, Field (L z)) (_ : ∀ z, NumberField (L z))
      (j : ∀ z, F z.2 →+* L z) (v : ∀ z, FinPlace (L z)) (g : A →+* Ultrafield (flags A u) L),
      (∀ z, (v z).comap (j z) = w z.2) ∧
      (∀ᶠ z in flags A u, (v z).e < (v z).resPrime.val) ∧
      ∀ X : ∀ i, F i, g (algebraMap U A (m X)) = Ultrafield.mk (fun z => j z (X z.2)) := by
  let G (i : ι) := AlgebraicClosure (F i)
  have := DenseOpen.WittTransfer.Growth.ultra_closed (F := G) u
  let σ := Ultrafield.map (u := u) (fun i => algebraMap (F i) (G i))
  let := σ.toAlgebra
  let φ : A →ₐ[U] Ultrafield u G := IsAlgClosed.lift
  have h : ∀ x, φ.toRingHom (algebraMap U A x) = σ x := φ.commutes
  let L := Layer φ.toRingHom F
  have hn (z : Flags A ι) : NumberField (L z) := by
    have hfin : FiniteDimensional (F z.2) (L z) := hull_finite φ.toRingHom z.1 z.2
    have : CharZero (L z) := charZero_of_injective_ringHom
      (algebraMap (F z.2) (L z)).injective
    have : FiniteDimensional ℚ (L z) := FiniteDimensional.trans ℚ (F z.2) (L z)
    exact ⟨⟩
  let j (z : Flags A ι) := algebraMap (F z.2) (L z)
  choose v hv using fun z => extend_place (j z) (w z.2)
  obtain ⟨g,hg⟩ := realize φ.toRingHom h
  refine ⟨L,_,hn,j,v,g,hv,?_,hg⟩
  apply cofinally
  refine .of_forall fun s => ?_
  obtain ⟨c,hc⟩ := hull_degree φ.toRingHom h s
  filter_upwards [hc,hp.eventually (eventually_gt_atTop ((b*c : ℕ) : ℝ))] with n hn hp'
  have hk : (v (s,n)).resPrime = (w n).resPrime := by
    rw [← FinPlace.resPrime_comap (j (s,n)),hv]
  refine (Descent.e_le_degree _).trans_lt ?_
  rw [hk,← finrank_mul_finrank ℚ (F n) (L (s,n))]
  exact (Nat.mul_le_mul (hd n) hn).trans_lt (by exact_mod_cast hp')

end TameTower

section TameGerms
open Filter Topology Module
variable {ι A : Type} [Field A] {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} (w : ∀ i, FinPlace (F i)) (φ : A →+* Ultrafield u F)

abbrev O₀ (w : ∀ i, FinPlace (F i)) (n : ι) := ↥(integers (w n))
abbrev B₀ (w : ∀ i, FinPlace (F i)) (n : ι) := ModP (w n)
local notation "m" => Ultrafield.mk (u := u) (F := F)
local notation "ν" => Ultrafield.mk (u := u) (F := B₀ w)
local notation "T" => Ultrafield u (B₀ w)

def embed (w : ∀ i, FinPlace (F i)) (u : Ultrafilter ι) :
    (∀ i, O₀ w i) →+* Ultrafield u F :=
  (Ultrafield.mk (u := u) (F := F)).comp (RingHom.pi fun i => (integers (w i)).subtype.comp (Pi.evalRingHom _ i))

lemma in_range {X : ∀ n, F n} (h : ∀ᶠ n in u, (w n).abv (X n) ≤ 1) :
    m X ∈ (embed w u).range := by
  let Y (n) : O₀ w n := if hn : (w n).abv (X n) ≤ 1 then
    ⟨X n,(mem _ _).mpr hn⟩ else 0
  refine ⟨Y,Ultrafield.mk_eq_mk.mpr ?_⟩
  filter_upwards [h] with n hn
  change (Y n).val = X n
  simp only [Y,hn,↓reduceDIte]

/-- The valuation ring uses actual integrality on a large set of indices.
No degree restriction on the auxiliary stages is required here. -/
def domain : ValuationSubring A where
  toSubring := (embed w u).range.comap φ
  mem_or_inv_mem' x := by
    change φ x ∈ (embed w u).range ∨ φ x⁻¹ ∈ (embed w u).range
    let X := (φ x).rep
    by_cases h : ∀ᶠ i in u, (w i).abv (X i) ≤ 1
    · left
      rw [← Ultrafield.mk_rep (φ x)]
      exact in_range w h
    · right
      rw [not_eventually,Ultrafilter.frequently_iff_eventually] at h
      rw [map_inv₀,← Ultrafield.mk_rep (φ x),← Ultrafield.mk_inv]
      apply in_range
      filter_upwards [h] with i hi
      rw [Pi.inv_apply,map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hi)

local notation "O" => domain w φ

def reps (x : O) : ∀ i, O₀ w i :=
  (show φ x.val ∈ (embed w u).range from x.property).choose

lemma reps_spec (x : O) : m (fun i => (reps w φ x i).val) = φ x.val :=
  (show φ x.val ∈ (embed w u).range from x.property).choose_spec

lemma reps_eq {x : O} {X : ∀ i, F i} (h : m X = φ x.val) :
    ∀ᶠ i in u, (reps w φ x i).val = X i :=
  Ultrafield.mk_eq_mk.mp ((reps_spec w φ x).trans h.symm)

lemma domain_iff {x : A} {X : ∀ i, F i} (h : m X = φ x) :
    x ∈ O ↔ ∀ᶠ i in u, (w i).abv (X i) ≤ 1 := by
  constructor
  · intro hx
    filter_upwards [reps_eq w φ (x := ⟨x,hx⟩) h] with i hi
    rw [← hi]
    exact (mem _ _).mp (reps w φ ⟨x,hx⟩ i).property
  · intro hi
    change φ x ∈ (embed w u).range
    rw [← h]
    exact in_range _ hi

end TameGerms

section GermReduction
open Filter Topology Module
variable {ι A : Type} [Field A] {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} (w : ∀ i, FinPlace (F i)) (φ : A →+* Ultrafield u F)

local notation "O" => domain w φ
local notation "m" => Ultrafield.mk (u := u) (F := F)
local notation "ν" => Ultrafield.mk (u := u) (F := B₀ w)
local notation "T" => Ultrafield u (B₀ w)

def evalInt (x : O) : T := ν (fun i => reduce (w i) (reps w φ x i))

lemma evalInt_eq {x : O} (X : ∀ i, O₀ w i) (h : m (fun i => (X i).val) = φ x.val) :
    evalInt w φ x = ν (fun i => reduce (w i) (X i)) :=
  Ultrafield.mk_eq_mk.mpr ((reps_eq w φ h).mono fun i hi =>
    congrArg (reduce (w i)) (Subtype.ext hi))

def reductionMap : O →+* T where
  toFun := evalInt w φ
  map_one' := by
    rw [evalInt_eq w φ (fun _ => 1)]
    · simp only [map_one]; exact map_one (ν)
    · exact (map_one (m)).trans (map_one φ).symm
  map_zero' := by
    rw [evalInt_eq w φ (fun _ => 0)]
    · simp only [map_zero]; exact map_zero (ν)
    · exact (map_zero (m)).trans (map_zero φ).symm
  map_add' x y := by
    rw [evalInt_eq w φ (fun i => reps w φ x i + reps w φ y i)]
    · simp only [map_add]; exact map_add (ν) _ _
    · exact (map_add (m) _ _).trans ((congrArg₂ (· + ·) (reps_spec w φ x)
        (reps_spec w φ y)).trans (map_add φ x.val y.val).symm)
  map_mul' x y := by
    rw [evalInt_eq w φ (fun i => reps w φ x i * reps w φ y i)]
    · simp only [map_mul]; exact map_mul (ν) _ _
    · exact (map_mul (m) _ _).trans ((congrArg₂ (· * ·) (reps_spec w φ x)
        (reps_spec w φ y)).trans (map_mul φ x.val y.val).symm)

def symbol (x : A) : T :=
  ν (fun i => reduce (w i) (lift (w i) ((φ x).rep i)))

lemma symbol_eq {x : A} {X : ∀ i, F i} (h : m X = φ x) :
    symbol w φ x = ν (fun i => reduce (w i) (lift (w i) (X i))) := by
  refine Ultrafield.mk_eq_mk.mpr ?_
  filter_upwards [Ultrafield.mk_eq_iff.mp h] with i hi
  exact congrArg (fun a => reduce (w i) (lift (w i) a)) hi.symm

end GermReduction

end VojtaGVF.Tame
