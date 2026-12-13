import Tied

/-! Opposing actual walls of doubled depth three. An integral edge
changes either such coordinate by at most one. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}

structure Walls (S : Smooth V I) (z : L4) where
  a : I
  b : I
  da : S.D z a = 3
  db : S.D z b = 3
  neg : S.row b = -S.row a

variable (S) in
theorem retained {v w : V} {k : ℤ} {i : I} (hw : w.val = v.val + k • S.step v i)
    (j : I) (hj : S.row j v = S.height j) (hji : j ≠ i) : S.row j w = S.height j := by
  have he := S.off_step v j i hj hji
  rw [normal,extend_at] at he
  rw [hw,map_add,map_zsmul,show S.row j (S.step v i) = 0 by exact_mod_cast he,smul_zero,add_zero,hj]

variable (S) in
theorem reverse_direction {v w : V} {k : ℤ} {i j : I}
    (hw : w.val = v.val + k • S.step v i) (hi : S.row i v = S.height i)
    (hj : S.row j w = S.height j) (hn : S.row j v ≠ S.height j) :
    embed (S.step w j) = -(S.row i (S.step w j):ℝ) • embed (S.step v i) := by
  let r := embed (S.step w j)
  let q := S.row i (S.step w j)
  have h : r = -(q:ℝ) • embed (S.step v i) := by
    apply sub_eq_zero.mp
    apply S.separates v
    intro l hl
    change S.normal l _ = 0
    rw [map_sub,map_smul,smul_eq_mul]
    by_cases hli : l=i
    · subst l
      rw [S.at_step _ _ hi,show S.normal i r = (q:ℝ) from extend_at _ _]
      ring
    have hlj : l ≠ j := by rintro rfl; contradiction
    rw [S.off_step _ _ _ hl hli,show S.normal l r = 0 from
      S.off_step _ _ _ (S.retained hw _ hl hli) hlj]
    ring
  exact h

variable (S) in
theorem reverse_unit {v w : V} {k : ℤ} {i j : I}
    (hw : w.val = v.val + k • S.step v i) (hi : S.row i v = S.height i)
    (hj : S.row j w = S.height j) (hn : S.row j v ≠ S.height j) :
    S.row j (S.step v i) = 1 ∨ S.row j (S.step v i) = -1 := by
  let r := embed (S.step w j)
  let q := S.row i (S.step w j)
  have h : r = -(q:ℝ) • embed (S.step v i) := S.reverse_direction hw hi hj hn
  have hr : S.normal j r = -1 := S.at_step w j hj
  rw [h,map_smul,smul_eq_mul,normal,extend_at] at hr
  have hh : (S.row j (S.step v i):ℝ) * q = 1 := by linarith
  exact Int.eq_one_or_neg_one_of_mul_eq_one (show S.row j (S.step v i)*q=1 by exact_mod_cast hh)

namespace Walls
variable (W : S.Walls z)

def swap : S.Walls z := ⟨W.b,W.a,W.db,W.da,by rw [W.neg,neg_neg]⟩
def g (v : V) (i : I) := S.speed v (S.row W.a) i

theorem swapped (v : V) (i : I) : W.swap.g v i = -W.g v i := by
  simp [g,speed,swap,W.neg]

theorem depth (v : V) : S.level W.a v + S.level W.b v = 3 := by
  have h := W.da
  have h' := W.db
  unfold D at h h'
  rw [W.neg,AddMonoidHom.neg_apply] at h'
  unfold level
  rw [W.neg,AddMonoidHom.neg_apply]
  omega

theorem box (v : V) : 0 ≤ S.level W.a v ∧ S.level W.a v ≤ 3 := by
  have := S.level_nonneg W.a v
  have := S.level_nonneg W.b v
  have := W.depth v
  omega

theorem axis [DecidableEq I] (v : V) (i : I) (h : S.level W.a v = 0) :
    W.g v i = if W.a = i then 1 else 0 := by
  have hh := (S.level_zero _ _).mp h
  unfold g speed
  split
  · rename_i he
    subst i
    rw [step,if_pos hh,S.dual v _ hh];norm_num
  rename_i hn
  have hx := S.off_step v W.a i hh hn
  rw [normal,extend_at] at hx
  rw [show S.row W.a (S.step v i) = 0 by exact_mod_cast hx,neg_zero]

theorem upper [Fintype I] (v : V) (i : I) : W.g v i ≤ 1 := by
  classical
  by_contra! h
  have hi := S.live v _ _ (show S.speed v (S.row W.a) i ≠ 0 from (by change W.g v i ≠ 0;omega))
  obtain ⟨w,k,hk,hw⟩ := S.edge_exists v i hi
  have he : S.level W.a w = S.level W.a v + k*W.g v i := by
    unfold level g speed
    rw [hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
    ring
  have hv := W.box v
  have hw' := W.box w
  have h₀ : S.level W.a v ≠ 0 := by
    intro h'
    rw [W.axis v i h'] at h; split at h <;> omega
  have h₁ : 0 < S.level W.a v := by omega
  have hh : S.level W.a w = 3 := by nlinarith
  have hl : S.level W.b w = 0 := by linarith [W.depth w]
  have hn : S.row W.b v ≠ S.height W.b := by
    intro h'
    have h'' := (S.level_zero _ _).mpr h'
    have := W.depth v
    nlinarith
  have hr := S.reverse_unit hw hi ((S.level_zero _ _).mp hl) hn
  rw [W.neg,AddMonoidHom.neg_apply] at hr
  unfold g speed at h
  omega

theorem unit [Fintype I] (v : V) (i : I) : -1 ≤ W.g v i ∧ W.g v i ≤ 1 := by
  have h := W.swap.upper v i
  rw [W.swapped] at h
  exact ⟨by omega,W.upper v i⟩

end Walls
end Oda.Concrete.Smooth
