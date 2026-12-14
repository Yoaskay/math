module

public import VojtaGVF.EulerAt
public import VojtaGVF.Plucker
import VojtaGVF.Coherent
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

@[expose] public section
noncomputable section
open Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.LogFibre

section ShortTangent
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}

open logCotangent
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

variable {M : ModSh X.𝒪} {P : X.Line} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F] [NumberField F]

variable {a : J → X.Raw} {s : I → (logCotangent π D).Raw}

open scoped Matrix

variable {x : X.pt F} {R : ReductionModel π} {w : FinPlace F}
  {U : Cover π D n} {θ : Tangent π D x}
open Descent (prime clear)

variable {S : ℕ} {T : ℝ} {C : PlaceBound}
  {b : Basis (Fin n) F (Tangent π D x)}

/-- One stage of the geometric short basis theorem, in the prescribed
norms. The small-prime cutoff is independent of the stage. -/
structure ShortBasis (R : ReductionModel π) (D : Set X)
    (a : J → X.Raw) (s : I → (logCotangent π D).Raw) (U : Cover π D n)
    (x : X.pt F) (S : ℕ) (T : ℝ) (b : Basis (Fin n) F (Tangent π D x)) : Prop where
  infinite : ∀ w : NumberField.InfinitePlace F, ∀ i, norm a s x (.inf w) (b i) ≤ Real.exp T
  excluded : ∀ w : FinPlace F, w.resPrime.val ≤ S → ∀ i, norm a s x (.fin w) (b i) ≤ 1
  good : ∃ c : Fin n → (p : Nat.Primes) → ZMod p.val,
    ∀ w : FinPlace F, S < w.resPrime.val → w.e < w.resPrime.val ∧
      ∃ θ, EulerLift R D a s U x w θ ∧ ∀ i,
        norm a s x (.fin w) ((w.resPrime.val : F) • b i) ≤ 1 ∧
        norm a s x (.fin w) ((w.resPrime.val : F) • b i - ((c i w.resPrime).val : F) • θ)
          ≤ w.abv w.resPrime.val

def Sufficient (C : PlaceBound) (S : ℕ) : Prop :=
  (∀ p : Nat.Primes, S < p.val → C (some p) = 0) ∧
  ∀ p : Nat.Primes, Real.exp (C (some p)) ≤ S

lemma sufficiently_large (C : PlaceBound) : ∃ N, ∀ S, N ≤ S → Sufficient C S := by
  obtain ⟨r,hr⟩ := (C.finite_range.image Real.exp).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt r
  let L := C.support.sup fun i => i.elim 0 (fun p => p.val)
  refine ⟨max L m,fun S hS => ⟨fun p hp => ?_,fun p => ?_⟩⟩
  · by_contra he
    have hi : p.val ≤ L :=
      Finset.le_sup (f := fun i => i.elim 0 (fun q => q.val)) (Finsupp.mem_support_iff.mpr he)
    exact hp.not_ge (hi.trans ((le_max_left _ _).trans hS))
  · have hl : m ≤ S := (le_max_right _ _).trans hS
    exact (hr (Set.mem_image_of_mem Real.exp (Set.mem_range_self (some p)))).trans
      (hm.le.trans (by exact_mod_cast hl))

def scaled (S : ℕ) (b : Basis (Fin n) F (Tangent π D x)) :=
  b.isUnitSMul fun _ => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero (R := F) |>.mpr (Descent.clear_ne S))

omit [NumberField K] in
lemma scaled_eq (S : ℕ) (j : Fin n) :
    scaled S b j = (clear S : F) • b j :=
  Basis.isUnitSMul_apply _ _

lemma lift_stage (snc : SNC π D) (hc : ∀ w : Place F, Compares R D a s U x w (C w.base))
    (hS : Sufficient C S)
    (htrans : ∀ w : FinPlace F, S < w.resPrime.val → ∀ j k l,
      Transition a s x w (U.m j) (U.m k l))
    (h : Descent.Admissible (fun p : U.A × Fin n => x.eval (raw (U.m p.1 p.2))) S
      (fun i p => b i (test π D (U.m p.1 p.2) x.support)) T) :
    ShortBasis R D a s U x S (C none + (Real.log (clear S) + T)) (scaled S b) := by
  obtain ⟨hi,hb,⟨c,hc'⟩,he⟩ := h
  refine ⟨fun w j => ?_,fun w hw j => ?_,⟨fun i => residue (clear S) (c i),fun w hw => ?_⟩⟩
  · obtain ⟨_,i,_,_,hu⟩ := hc (.inf w)
    apply (hu _).1.trans
    rw [Real.exp_add,Place.base_inf]
    refine mul_le_mul_of_nonneg_left (peak_le (Real.exp_pos _).le fun k => ?_) (Real.exp_pos _).le
    have hp : 0 < (clear S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Descent.clear_ne S)
    rw [scaled_eq,LinearMap.smul_apply,smul_eq_mul,Place.abv_inf,map_mul,
        Real.exp_add,Real.exp_log hp]
    change w (clear S : F) * _ ≤ _
    rw [w.map_natCast]
    exact mul_le_mul_of_nonneg_left (hi w j (i,k)) hp.le
  · obtain ⟨_,i,_,_,hu⟩ := hc (.fin w)
    apply (hu _).1.trans
    have hl := Descent.clear_le w hw (hS.2 w.resPrime)
    rw [Place.base_fin]
    refine le_trans (mul_le_mul_of_nonneg_left
      (peak_le (w.abv.nonneg (clear S)) fun k => ?_) (Real.exp_pos _).le) ?_
    · rw [scaled_eq,LinearMap.smul_apply,smul_eq_mul,Place.abv_fin,map_mul]
      exact mul_le_of_le_one_right (w.abv.nonneg _) (hb w hw j (i,k))
    · rw [mul_comm]
      exact hl.trans w.abv_resPrime_lt_one.le
  · have hzero := hc (.fin w)
    rw [Place.base_fin,hS.1 _ hw] at hzero
    obtain ⟨θ,hθ⟩ := euler_at snc hzero (htrans w hw)
    refine ⟨he w hw,θ,hθ,fun j => ?_⟩
    obtain ⟨i,_,_,hi,hv⟩ := hθ.2.2
    rw [hi,hi,scaled_eq]
    have hc₁ (k) := hc' w hw j (i,k)
    have hc₂ k := Descent.scale_mod w (hc₁ k).1
      ((hc₁ k).2.trans_eq w.abv_resPrime.symm) (clear S)
    refine ⟨peak_le zero_le_one (fun k => (hc₂ k).1),peak_le (w.abv.nonneg _) fun k => ?_⟩
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      frame,hv,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    exact residue_le w _ _ (Tame.integral ..) ((hc₂ k).2.trans_eq w.abv_resPrime.symm)

end ShortTangent

section CommonTwist
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K} {P : X.Line}
  {M : ModSh.{0,0,0} X.𝒪}

private def fromTwist (h : M.FP) (d : (h.ihom X.𝒪.self).Raw)
    (hd : ∀ x, (h.ihom X.𝒪.self).TwRegAt P x d) : M.Hom P.toMod where
  stalk z := d z
  good := Sheets.map_of_regAt fun z v hv => by
    obtain ⟨u,hu⟩ := P.exists_frame z
    exact hu.frame_iff.mpr (h.regAt_ihom_iff.mp (hu.tw_iff.mp (hd z)) v hv)

include π in
/-- Both metrics in (7.3) can use the same P. -/
theorem exists_metrics [IsProjective π] [LocallyOfFiniteType π] (h : M.FP) :
    ∃ (P : X.Line) (J : Type) (_ : Fintype J) (m n : ℕ)
      (a : J → X.Raw) (s : Fin m → M.Raw) (t : Fin n → M.Hom P.toMod),
      P.Generates a ∧ System M P s ∧
      ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤ := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hd := Coherent.dual_fp h
  obtain ⟨P,hP⟩ := IsProjective.exists_isAmple π
  have := hP.compactSpace
  obtain ⟨r,ha,hs,ht⟩ := (hP.eventually_globallyGenerated.and
    ((hP.eventually_generated h.qc h.ft).and (hP.eventually_generated hd.qc hd.ft))).exists
  obtain ⟨J,_,a,ha⟩ := ha.exists_generates
  obtain ⟨m,hm⟩ := hs.finite_genOn isCompact_univ (fun y _ => (h.ft.twist _ y))
  obtain ⟨n,hn⟩ := ht.finite_genOn isCompact_univ (fun y _ => (hd.ft.twist _ y))
  obtain ⟨s,hs,hg⟩ := ModSh.genOn_iff_span.mp hm
  obtain ⟨t,ht,hf⟩ := ModSh.genOn_iff_span.mp hn
  exact ⟨P^r,J,Fintype.ofFinite J,m,n,a,s,
    (fun i => fromTwist h (P := P^r) (t i) (fun z => ht i (x := z) trivial)),
    ha,⟨fun i y => hs i (x := y) trivial,fun y => hg y trivial⟩,fun y => hf y trivial⟩

end CommonTwist

section GeometricBasis
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}

open logCotangent
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

variable {M : ModSh X.𝒪} {P : X.Line} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F] [NumberField F]

variable {a : J → X.Raw} {s : I → (logCotangent π D).Raw}

open scoped Matrix

open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
local notation "η" => genericPoint X

variable {ι : Type} {u : Ultrafilter ι} {E : ι → Type}
  [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  {x : ∀ i, X.pt (E i)} {r : ℕ}
  (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
  (hd : ∀ i, finrank ℚ (E i) ≤ r) (snc : SNC π D)

include snc in
omit [NumberField K] in
/-- The hypotheses on the metric can always be realized in the
projective case. The argument is also valid in relative dimension zero. -/
theorem exists_system [IsProjective π] :
    ∃ (P : X.Line) (J : Type) (_ : Fintype J) (m n : ℕ)
      (a : J → X.Raw) (s : Fin m → (logCotangent π D).Raw)
      (t : Fin n → (logCotangent π D).Hom P.toMod),
      P.Generates a ∧ System (logCotangent π D) P s ∧
      ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤ := by
  have := snc.smooth
  obtain ⟨n,hn⟩ := constRdim π
  exact exists_metrics (π := π) (logCotangent.vb snc hn).vb.fp

variable [IsProper π] (R : ReductionModel π)
  (ha : P.Generates a) (hs : System (logCotangent π D) P s)
  {H : ι → ℝ} (hh : Tendsto H u atTop)
include hx hd snc ha hs hh

/-- §7, in the actual fibres. The finite chart cover and both systems of
global generators may be prescribed before the sequence is chosen. -/
theorem short_in_cover (U : Cover π D n) (hn : π.rdim η = n)
    (hb : Model.Growth u H x) (N : ℕ) :
    ∃ S : ℕ, N ≤ S ∧ ∃ T : ι → ℝ, Tendsto (fun i => T i / H i) u (𝓝 0) ∧
      ∀ᶠ i in u, (x i).support ∉ D ∧ 0 ≤ T i ∧
        ∃ b : Basis (Fin n) (E i) (Tangent π D (x i)), ShortBasis R D a s U (x i) S (T i) b := by
  obtain ⟨C,hC⟩ := norm_comparison R snc ha hs U
  obtain ⟨m,hm⟩ := sufficiently_large C
  obtain ⟨k,hk⟩ := transitions (a := a) (s := s) hx hd snc U
  let l (p : U.A × Fin n) := U.m p.1 p.2
  have hl (p : U.A × Fin n) := (U.at_generic snc p.1).generic snc p.2
  obtain ⟨S,hS,T,hT,h⟩ := short hx snc l (fun p => (hl p).1) (fun p => (hl p).2)
    hn hh hb hd (max N (max m k))
  obtain ⟨hN,hm',hk'⟩ := (show N ≤ S ∧ m ≤ S ∧ k ≤ S by simpa only [max_le_iff] using hS)
  have ht : 0 ≤ C none := by
    obtain ⟨i,_⟩ := h.exists
    have h₀ := (hC (x i) (.inf Classical.ofNonempty)).1
    rwa [Place.base_inf] at h₀
  have hu : 0 ≤ Real.log (Descent.clear S) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Descent.clear_ne S))
  refine ⟨S,hN,fun i => C none + (Real.log (Descent.clear S) + T i),?_,?_⟩
  · simpa only [add_div,zero_add] using (tendsto_const_nhds (x := C none) |>.div_atTop hh).add
      ((tendsto_const_nhds (x := Real.log (Descent.clear S)) |>.div_atTop hh).add hT)
  have hg := generic_avoid snc.isClosed (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  filter_upwards [h,hk,hx.eventually (snc.isClosed.isOpen_compl.mem_nhds hg)] with i hi hi' hx
  obtain ⟨h₀,b,hb⟩ := hi
  exact ⟨hx,add_nonneg ht (add_nonneg hu h₀),scaled S b,
    lift_stage snc (hC (x i)) (hm S hm') (fun w hw => hi' w (hk'.trans_lt hw)) hb⟩

/-- Starting just with a big height of size O(H). Includes dimension zero
and one prime-field scalar per vector and rational prime. -/
theorem short_tangent {L : X.Line} (hL : Big L) {g : X → ℝ} (wg : IsWeil L g)
    (hg : ∃ c : ℝ, ∀ᶠ i in u, g (x i).support ≤ c * H i) (N : ℕ) :
    ∃ (n : ℕ) (_ : ∀ z, π.rdim z = n) (U : Cover π D n) (S : ℕ),
      N ≤ S ∧ ∃ T : ι → ℝ, Tendsto (fun i => T i / H i) u (𝓝 0) ∧
        ∀ᶠ i in u, (x i).support ∉ D ∧ 0 ≤ T i ∧
          ∃ b : Basis (Fin n) (E i) (Tangent π D (x i)), ShortBasis R D a s U (x i) S (T i) b := by
  have := snc.smooth
  obtain ⟨n,hn⟩ := constRdim π
  obtain ⟨U⟩ := frame_cover snc hn
  exact ⟨n,hn,U,short_in_cover hx hd snc R ha hs hh U (hn _)
    (Model.growth_of_big hx π hL wg hh hg) N⟩

end GeometricBasis

end VojtaGVF.LogFibre
