import L39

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

theorem OuterRim.cover {p:R4} (R:S.OuterRim i j p)
    (H:S.Carpet i j 0 0) :
    ∃x∈S.plank i j 1 0,p-embed x∈hull V:=by
  obtain ⟨hn,v,hi,hj⟩:=R.side
  obtain ⟨h,k,M⟩:=board_of hn hi hj
  have nn(l) (hl:S.Arch i j l):0≤S.floors p l:=floors_nonneg (R.inside _ hl.side)
  exact M.puncture (u':=0) (v':=0) p (by simp [R.sum]) (by simp [R.tight]) (fun _ _ _ N=>N.at_corner)
    (q:=S.floors p) (fun _ _=>Int.floor_le _)
    (fun _ _ _ N=>⟨0,0,N.unit,nn _ N.arch,nn _ N.swap.arch⟩)
    (H.mask p (by simp [R.sum]) (by simp [R.tight])) (fun _ _ _ N h=>N.tender_i h)

theorem no_carpet (H:¬S.Carpet i j 0 0) :
    ∃v:V,∃h k l c d' y₁ y₂,S.Triangle v y₁ y₂ h k l i j 1 c d' :=by
  unfold Carpet at H;push Not at H
  obtain ⟨v,h,k,M,a,b,ha,hb,h⟩:=H
  refine ⟨v,_,_,M.roll.triangle_of_missing ?_⟩
  intro E
  apply h
  rcases ha with rfl|rfl <;>rcases hb with rfl|rfl
  · exact M.at_corner
  · exact M.roll.switch.unit.switch.roll_back
  · exact M.roll.unit.roll_back
  exact E.roll_back

end Oda.Concrete.Smooth

