import P136

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal
variable (F : Diagonal S i B X β o e r s H P Q a b c d)
variable {E : F.Extreme (!β)} (K : F.Oriented z E) {p q l : ℝ} {y : L4}

omit [Fintype I] in
theorem return_val (l u : ℝ) (x : L4) :
    F.val 1 0 l x + (F.top E).complement.val a c u x =
      a+l+(a*((d:ℝ)+c-1)-c+u-l)*(1-(F.zi x:ℝ)) := by
  obtain ⟨g,s,v⟩ := (F.top E).complement_coords x
  have ex := (F.inverse_coords E x).1
  unfold val Yv
  rw [g,s,v,(F.top_coords E x).1,ex]
  push_cast;ring

variable (A : S.Team z i B N T X) [Fintype α] (R : S.Outside z i)
include A R

theorem finish_side {δ : Bool} {p : F.Extreme δ} (h : δ=(!β)) (K : F.Oriented z p) :
    ∃l,F.belt z d c l ∧
      ∀x,Summit (S.zoneSites z i δ) (-F.scan d c l) x → 1<F.zi x := by
  subst δ
  have D := F.rise_low K A R
  have b : F.belt z d c (D.slope (F.ray d c)) := D.cross _
  exact ⟨_,b,fun _ h=>F.far_end K A R b h⟩

include K in
theorem two_sides :
    ∃l u,F.belt z 1 0 l ∧ (F.top E).complement.belt z a c u ∧
      ∀x,Summit (S.zoneSites z i β) (-(F.top E).complement.scan a c u) x →
        F.zi x<0 := by
  have Q := F.rise_low K A R
  have J : F.belt z 1 0 (Q.slope (F.ray 1 0)) := Q.cross _
  obtain ⟨u,D,G⟩ := (F.top E).complement.finish_side A R (Bool.not_not β).symm
    (F.opposite_end A R E K)
  refine ⟨_,_,J,D,fun x h=>?_⟩
  have e := G x h
  rw [((F.top E).complement_coords x).1,(F.top_coords E x).1] at e;omega

end Diagonal
end LastForty

end Oda.Concrete.Smooth
