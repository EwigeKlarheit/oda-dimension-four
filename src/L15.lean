import L14

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

structure Outside (S : Smooth V I) (z:L4) (i:I) : Prop where
  nonneg : ∀l,0≤S.D z l
  one : S.D z i=1
  miss : ¬Split V z

theorem single_board (hi:S.level i v=0) : ∃j h k,S.Board v i j h k:=by
  classical
  have ha := (S.active_eq v i).mpr ((S.level_zero _ _).mp hi)
  have hb : ((S.activeSet v).erase i).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem ha,S.active_card];decide)
  obtain ⟨j,hj⟩:=hb
  obtain ⟨hne,hv⟩:=Finset.mem_erase.mp hj
  exact ⟨j,board_of hne.symm hi ((S.level_zero _ _).mpr ((S.active_eq _ _).mp hv))⟩

def ActiveRow (S:Smooth V I) (i:I) (p:L4 →+ ℤ) :=
  ∃ d:L4,S.row i d=0 ∧ p d≠0

omit [Fintype I] in
theorem Flank.active (H:S.Flank i j) : S.ActiveRow i (S.row j) := by
  obtain ⟨hne,v,hi,hj⟩:=H
  exact ⟨S.step v j,S.coeff_zero hi hne,by rw [S.coeff_unit hj];decide⟩

omit [Fintype I] in
theorem ActiveRow.neg (H:S.ActiveRow i p) : S.ActiveRow i (-p):=by
  obtain ⟨d,h,e⟩:=H
  exact ⟨d,h,by simpa using e⟩
namespace Board
variable (M : S.Board v i j h k)
include M

theorem walls (R:S.Outside z i) : 3≤S.D z j ∧ 3≤S.D z h ∧ 3≤S.D z k :=
  ⟨(M.belt R.one R.nonneg R.miss).2,(M.rotate.belt R.one R.nonneg R.miss).2,
   (M.rotate.rotate.belt R.one R.nonneg R.miss).2⟩

theorem loss (p : L4 →+ ℤ) (x : L4) :
    p v - p x = S.speed v p i*S.sl i x +
      S.speed v p j*S.sl j x + S.speed v p h*S.sl h x + S.speed v p k*S.sl k x := by
  classical
  have he := S.deficit_eq v p x
  have hf : S.deficit v p x = ∑ r ∈ ({i,j,h,k}:Finset I),
      S.speed v p r*S.sl r x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro l _ hl
    have hl' : S.row l v ≠ S.height l := fun e =>
      hl (by simpa only [Finset.mem_insert,Finset.mem_singleton] using
        M.all_rows ((S.level_zero _ _).mpr e))
    simp [speed,step,hl']
  rw [hf] at he
  simp [M.ij,M.ih,M.ik,M.jh,M.jk,M.hk] at he
  linarith only [he]

theorem mixed_loss (p : L4 →+ ℤ) (hi:S.D z i=1) :
    p v + p (S.firstSite v i) - p z = S.speed v p j*S.D z j +
      S.speed v p h*S.D z h + S.speed v p k*S.D z k := by
  have he:=M.loss p (z-0)
  simp only [sl_sub,hi,map_sub,map_zero] at he
  have hf:=M.loss p 0
  rw [map_zero] at hf
  have h₁:S.speed v p i=p v-p (S.firstSite v i):=by rw [speed,firstSite,map_add];ring
  linarith only [he,hf,h₁]

end Board

end Oda.Concrete.Smooth

