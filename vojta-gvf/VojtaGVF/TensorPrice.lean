module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import Mathlib.Tactic.Ring

/-!
§16 の導入例。既存の平面上の値の積則・直和則を、実際の行列積の係数配列に適用する。
大域の値には `H.toPrice`、有限素点には `P.price` を代入できる。
-/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
namespace VojtaGVF.TensorGeometry

variable {I K : Type} [Field K]

/-- 添字は左の行列の成分、右の行列の成分、積の成分の逆順。 -/
abbrev Axes (I : Type) := (I × I) × (I × I) × (I × I)

def mm (I K : Type) [Field K] : Axes I → K
  | ((i,j), (l,k), (r,s)) => if i = s ∧ j = l ∧ k = r then 1 else 0

/-- 縮約したとき、行列積の全成分を再現する。 -/
theorem contract [Fintype I] (A B : Matrix I I K) (i k : I) :
    ∑ x : I × I, ∑ y : I × I, mm I K (x,y,(k,i)) * A x.1 x.2 * B y.1 y.2 =
      (A * B) i k := by
  simp [Fintype.sum_prod_type, mm, ite_and, ite_mul, Matrix.mul_apply]

def regroup (I : Type) : Axes I ≃ Axes I where
  toFun x := ((x.1.1, x.2.2.2), (x.1.2, x.2.1.1), (x.2.1.2, x.2.2.1))
  invFun x := ((x.1.1, x.2.1.1), (x.2.1.2, x.2.2.1), (x.2.2.2, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- 頂点ごとの二添字を、どの辺の両端で共有するかに従って並べ直す。 -/
theorem three_wires :
    mm I K = tmul (wire I K) (tmul (wire I K) (wire I K)) ∘ regroup I := by
  funext ⟨⟨i,j⟩,⟨l,k⟩,r,s⟩
  by_cases h : i = s <;> by_cases g : j = l <;> simp [h, g, mm, tmul_apply, regroup, wire]

def vertices (a b c : Plane) (I : Type) : Layout Plane (Axes I) :=
  ((Layout.wire a c I).prod ((Layout.wire a b I).prod (Layout.wire b c I))).comap
    (regroup I)

variable {v : AbsoluteValue K ℝ} (P : PlanePrice v) (a b c : Plane)

/-- 三本の独立な辺の費用は周長に比例する。 -/
theorem matrix_price (I : Type) [Finite I] [Nonempty I] :
    P.val (vertices a b c I) (mm I K) =
      ↑((dist a b + dist b c + dist c a) * Real.log (Nat.card I)) := by
  rw [vertices, three_wires, P.val_comap, P.val_tmul, P.val_tmul,
    P.val_wire, P.val_wire, P.val_wire, Flat.Cap.width_pair, Flat.Cap.width_pair,
    Flat.Cap.width_pair, dist_comm a c, ← WithBot.coe_add, ← WithBot.coe_add]
  congr 1
  ring

/-- 三点に同じ一つの番号を配る場合の費用は半周長に比例する。 -/
theorem shared_price (I : Type) [Finite I] [Nonempty I] :
    P.val (Layout.shared ![a,b,c] I) (shared (Fin 3) I K) =
      ↑((dist a b + dist b c + dist c a) / 2 * Real.log (Nat.card I)) := by
  have h : Finset.univ.image ![a,b,c] = {a,b,c} := by
    ext
    simp [Fin.exists_fin_succ, eq_comm]
  rw [P.val_shared, h, Flat.Cap.width_triangle]
  rfl

def diagonal (d : I → K) : I × I → K :=
  fun p => if p.1 = p.2 then d p.1 else 0

/-- 対角テンソルの値は係数の対数絶対値の soft maximum。 -/
theorem diagonal_price [Fintype I] (d : I → K) :
    P.val (Layout.wire a b I) (diagonal d) =
      soft (dist a b) (fun i => logBot (v (d i))) := by
  let T (i : I) := d i • (fun p : I × I => if p = (i,i) then (1:K) else 0)
  have h : diagonal d = ∑ i, T i := by
    funext ⟨j,k⟩
    simp [T, diagonal, ite_and, eq_comm]
  rw [h, P.direct (s := {a,b}) (by simp)]
  · simp [T, Flat.Cap.width_pair, P.val_smul, P.val_delta]
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro r hr i j x y he hx hy
    simp [T] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [hx.1, hy.1] at he
    exact hr.elim he.1 he.2

theorem unit_diagonal (hab : dist a b = 1) (t : K) :
    P.val (Layout.wire a b Bool) (diagonal (fun i : Bool => if i then t else 1)) =
      ↑(Real.log (1 + v t)) := by
  rw [diagonal_price, hab]
  apply expBot_injective
  have ht := v.nonneg t
  have h := expBot_soft (by norm_num : (1:ℝ) ≠ 0)
    (fun i : Bool => logBot (v (if i then t else 1)))
  simp only [inv_one, scaleBot_one] at h
  rw [h, expBot_coe, Real.exp_log (by positivity)]
  simp [expBot_logBot ht, add_comm]

def exampleMatrix (p : K) (m : ℕ) : Bool × Bool → K :=
  diagonal (fun i : Bool => if i then p ^ m else 1)

theorem precision (hab : dist a b = 1) (H : ColdPrice K) {p : K} (hp : p ≠ 0)
    (hv : v p < 1) :
    let L := Layout.wire a b Bool
    let gap := fun m => H.real L (exampleMatrix p m) - P.real L (exampleMatrix p m)
    (∀ m, H.real L (exampleMatrix p m) = Real.log 2 ∧
      P.real L (exampleMatrix p m) = Real.log (1 + v p ^ m) ∧
      gap m = Real.log (2 / (1 + v p ^ m))) ∧ StrictMono gap := by
  intro L gap
  have hvp : 0 < v p := v.pos hp
  have hf (m : ℕ) : H.real L (exampleMatrix p m) = Real.log 2 ∧
      P.real L (exampleMatrix p m) = Real.log (1 + v p ^ m) := by
    simp only [L, exampleMatrix, FlexPrice.real, unit_diagonal _ _ _ hab, map_pow,
      trivAV_eq_one hp, one_pow]
    norm_num
  constructor
  · intro m
    refine ⟨(hf m).1, (hf m).2, ?_⟩
    rw [Real.log_div (by norm_num) (by positivity), ← (hf m).1, ← (hf m).2]
  · apply strictMono_nat_of_lt_succ
    intro m
    dsimp only [gap]
    rw [(hf m).1, (hf (m+1)).1, (hf m).2, (hf (m+1)).2]
    have hlt : v p ^ (m + 1) < v p ^ m := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hvp m) hv
    apply sub_lt_sub_left
    apply Real.log_lt_log (by positivity)
    gcongr

end VojtaGVF.TensorGeometry
