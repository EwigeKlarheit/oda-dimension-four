import J84

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
theorem stop_split (hd : ∀ d, 3 ≤ S.D z d) (hi : S.D z i=4) (hj : S.D z j=3)
    (he : i ≠ j) (hw : S.level i w=1) {a : I} (ha : a≠j)
    (ha' : S.speed w (S.row i) a= -1)
    (hn : ∀ u, u ≠ j → S.speed w (S.row i) u ≤ 0) : Split V z := by
  classical
  let p := S.speed w (S.row i)
  have hp : (∑ u, S.D z u * p u)=2 := by
    unfold p;rw [S.speed_price];unfold level at hw;unfold D at hi;omega
  have hb : 2 ≤ p j := by
    let F := Finset.univ.erase j
    have hs : a ∈ F := Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩
    have h₀ : (∑ u ∈ F.erase a, S.D z u*p u) ≤ 0 := by
      apply Finset.sum_nonpos;intro u hu
      exact mul_nonpos_of_nonneg_of_nonpos (by have := hd u;omega)
        (hn _ (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1)
    have hp' : p a = -1 := ha'
    have hx := hd a
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),← Finset.sum_erase_add F _ hs,
      hp',hj,mul_neg_one] at hp
    omega
  let c := fun u => (if u=i then 1 else 0)-p u
  apply correction_split hd
  refine ⟨j,p j,c,hj.le.trans (by omega),hb,by simp [c,he.symm],?_,?_,?_⟩
  · intro u hne
    have h : p u ≤ 0 := hn u hne
    unfold c;split <;> omega
  · intro d
    simp only [c,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    have he : ∑ u, p u * (S.height u - S.row u d) = S.row i w - S.row i d := S.deficit_eq _ _ _
    rw [he];unfold level at hw;omega
  simp only [c,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,hp,hi]
  norm_num

end Oda.Concrete.Smooth

