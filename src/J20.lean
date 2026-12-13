import J19

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

def meet (S : Smooth V I) (i j : I) := ∃ v : V, S.level i v = 0 ∧ S.level j v = 0

theorem disjoint_label (hd : ∀ i, 3 ≤ S.D z i) {i j : I} (hi : S.D z i = 3)
    (hj : S.D z j = 3) (hne : i ≠ j) (hop : S.row i ≠ -S.row j)
    (h : ¬S.meet i j) : S.hasLabel z := by
  classical
  have hb (v : V) : 2*(S.row i + S.row j) v - (S.row i + S.row j) z ≤ 5 := by
    have := S.level_nonneg i v;have := S.level_nonneg j v
    have hn : ¬(S.level i v = 0 ∧ S.level j v = 0) := fun e => h ⟨v,e⟩
    simp only [AddMonoidHom.add_apply]
    unfold D at hi hj; unfold level at *;omega
  obtain ⟨k,he,hk⟩ := S.shallow hd (fun h => hop (eq_neg_of_add_eq_zero_left h)) hb
  have htt : S.D z k = 4 := by
    have := S.sl_row_eq (z:=z) he 0;have := hd k; omega
  have hk₁ : k ≠ i := by rintro rfl;omega
  have hk₂ : k ≠ j := by rintro rfl;omega
  refine ⟨k,1,{i,j},htt.le,.inl ⟨htt,le_rfl⟩,by simp [hk₁,hk₂],fun d => ?_,?_⟩
  · simp [hne]
    have := S.sl_row_eq (z:=z) he d;omega
  simp [hne,hi,hj,htt]

end Oda.Concrete.Smooth

