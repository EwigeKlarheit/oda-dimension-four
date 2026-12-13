import P106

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
variable {p : F.Extreme β} (K : F.Oriented z p) {y : L4}

def win (P Q : L4 →+ ℤ) (D : L4 → Prop) (z w : L4) := (S.LowSite z i β w ∧ D w) ∧
  ∀x,S.LowSite z i β x → D x → Q x<Q w ∨ Q x=Q w ∧ P x≤P w

omit [Fintype I] in
theorem best (R : S.Outside z i) (D : L4 → Prop)
    (hD : ∃x,S.LowSite z i β x ∧ D x) : ∃w,win (S:=S) (i:=i) (β:=β) P Q D z w := by
  classical
  obtain ⟨y,hy,hw⟩ := hD
  have fin : {x | S.LowSite z i β x ∧ D x}.Finite :=
    (zoneSites_finite R.one β).subset (fun _ h=>h.1)
  obtain ⟨p,hp,he⟩ := fin.toFinset.exists_max_image Q
    ⟨y,fin.mem_toFinset.mpr ⟨hy,hw⟩⟩
  let U := fin.toFinset.filter (fun x=>Q x=Q p)
  obtain ⟨w,h₁,h₂⟩ := U.exists_max_image P ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hw,h₃⟩ := Finset.mem_filter.mp h₁
  refine ⟨w,fin.mem_toFinset.mp hw,fun x ha hb=>?_⟩
  have hh := fin.mem_toFinset.mpr ⟨ha,hb⟩
  rcases ((he x hh).trans_eq h₃.symm).lt_or_eq with lt|eq
  · exact .inl lt
  exact .inr ⟨eq,h₂ x (Finset.mem_filter.mpr ⟨hh,eq.trans h₃⟩)⟩

omit [Fintype I] in
theorem tied_cut (a w y x : L4) (h : Q x<Q a ∨ Q x=Q a ∧ P x≤P a)
    (e : H x=H a) :
    cut H Q w y x<cut H Q w y a ∨
    cut H Q w y x=cut H Q w y a ∧ cut H P w y x≤cut H P w y a := by
  simp only [cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,e];omega

end Diagonal
end LastForty

end Oda.Concrete.Smooth
