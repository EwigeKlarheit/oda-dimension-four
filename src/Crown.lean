import Fractional

/-! Unit-adjoint geometry, dimension four. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Frame
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {S : Smooth V I} {x : R4} (B : S.Frame x)

theorem classify [Fintype I] (hx : S.adj x) (h : ¬∃ y : L4, embed y = x) : Nonempty B.Bad := by
  classical
  by_cases hn : ∃ i, ¬Whole (S.normal i x)
  · obtain ⟨i,hi⟩ := hn
    exact B.bad hx (S.row i) hi
  push Not at hn
  unfold Whole at hn
  choose z hz using hn
  obtain ⟨v,hv⟩ := S.nonempty
  apply (h _).elim
  refine ⟨∑ i, (-z i) • S.step ⟨v,hv⟩ i,?_⟩
  conv => rhs; rw [S.expansion ⟨v,hv⟩ x]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_neg, hz i]

namespace Bad
variable {B} (C : B.Bad)

theorem moved (i : Fin 4) :
    (embed (C.v i) : R4) = x + (∑ j, B.d j) - B.d i := by
  apply B.ext
  intro k
  have hs : ∑ j, S.normal (B.b k) (B.d j) = 1 := by simp [B.dual]
  rw [map_sub,map_add,map_sum,hs,B.dual,S.row_on,show S.normal (B.b k) x = _ from B.tight k]
  have h := C.mark i k
  unfold level at h
  split <;> rename_i hk
  · rw [if_pos hk] at h
    rw [show S.row (B.b k) (C.v i) = S.height (B.b k)-1 by omega]
    push_cast;ring
  rw [if_neg hk] at h
  rw [show S.row (B.b k) (C.v i) = S.height (B.b k) by omega]
  ring

theorem jump (i : Fin 4) : embed (S.step (C.v i) C.e) = (-2:ℝ) • B.d i := by
  let w := embed (S.step (C.v i) C.e)
  have off (k) (hk : k ≠ i) : S.normal (B.b k) w = 0 := by
    apply S.off_step _ _ _ _ (B.distinct C.frac k).symm
    exact (S.level_zero _ _).mp (by rw [C.mark,if_neg hk])
  apply B.ext
  intro k
  rw [map_smul,smul_eq_mul,B.dual]
  by_cases h : k=i
  · subst k
    have he : S.normal C.e w = -1 := S.at_step _ _ (C.hit i)
    rw [B.expand _ w,Finset.sum_eq_single i,C.value] at he
    · rw [if_pos rfl]
      change S.normal (B.b i) w = _
      linarith
    · intro j _ hj; rw [off _ hj,mul_zero]
    simp
  rw [if_neg h,mul_zero]
  exact off k h

def tip (i : Fin 4) : L4 := (C.v i).val + S.step (C.v i) C.e

theorem tip_value (i : Fin 4) :
    embed (C.tip i) = x + (∑ j, B.d j) - (3:ℝ) • B.d i := by
  rw [tip,map_add,C.moved,C.jump]
  match_scalars <;> ring

theorem tip_bound [Fintype I] (i : Fin 4) (r : I) : S.normal r (embed (C.tip i)) ≤ S.height r := by
  obtain ⟨w,k,hk,hw⟩ := S.edge_exists _ _ (C.hit i)
  have hv := S.on_vertex r (C.v i)
  have hw' := S.on_vertex r w
  rw [hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at hw'
  rw [tip,normal,extend_at,map_add]
  have : S.row r (C.v i) + S.row r (S.step (C.v i) C.e) ≤ S.height r := by
    by_cases hs : 0 ≤ S.row r (S.step (C.v i) C.e)
    · nlinarith
    omega
  exact_mod_cast this

def outer (i : Fin 4) : L4 := C.tip i - ∑ k, ((C.v i).val - (C.v k).val)
def inner (i : Fin 4) : L4 := C.outer i + S.step (C.v i) C.e

theorem outer_value (i : Fin 4) : embed (C.outer i) = x + B.d i := by
  rw [outer,map_sub,C.tip_value,map_sum]
  simp_rw [map_sub,C.moved,sub_sub_sub_cancel_left,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  match_scalars <;> ring

theorem inner_value (i : Fin 4) : embed (C.inner i) = x - B.d i := by
  rw [inner,map_add,C.outer_value,C.jump]
  match_scalars <;> ring

theorem good_outer [Fintype I] (i : Fin 4) : Site V 1 (C.outer i) := by
  apply one_site.mpr
  apply (S.exact_hull _).mpr
  intro r
  change S.normal r (embed (C.outer i)) ≤ (S.height r:ℝ)
  rw [C.outer_value,map_add]
  have h := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j _ => C.tip_bound j r)
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul] at h
  norm_num at h
  have hsum : ∑ j, S.normal r (embed (C.tip j)) =
      4 * S.normal r x + ∑ j, S.normal r (B.d j) := by
    simp_rw [C.tip_value,map_sub,map_add,map_smul,smul_eq_mul,map_sum,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul,← Finset.mul_sum]
    push_cast
    ring
  rw [hsum,C.tip_value,map_sub,map_add,map_sum,map_smul,smul_eq_mul] at h
  linarith

include C in
theorem twice : ∃ z : L4, embed z = (2:ℝ) • x := by
  refine ⟨C.outer 0 + C.inner 0,?_⟩
  rw [map_add,C.outer_value,C.inner_value,two_smul]
  abel

end Bad
theorem half_lattice [Fintype I] (hx : S.adj x) (hc : S.corner x) :
    ∃ z : L4, embed z = (2:ℝ) • x := by
  by_cases h : ∃ y : L4, embed y = x
  · obtain ⟨y,rfl⟩ := h;exact ⟨y+y,by rw [map_add,two_smul]⟩
  obtain ⟨A⟩ := S.frame hc
  obtain ⟨C⟩ := A.classify hx h
  exact C.twice
end Oda.Concrete.Smooth.Frame
