import P81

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
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem choose_band : F.Band z ∨ F.exchange.Band z := by
  obtain ⟨T⟩ := F.rows A
  obtain ⟨x,hx,h⟩ := F.below A R
  rcases T.pair hx h.le with e|e
  · exact .inl (T.band (T.orient hx h e.2.1))
  exact .inr (T.swap.band (T.swap.orient hx h e.2.1))

def peak (z w : L4) :=
  (S.LowSite z i β w ∧ F.W w) ∧ ∀x,S.LowSite z i β x → F.W x →
    F.xi w≤F.xi x ∧ F.yi x≤F.yi w

theorem summit (W : F.Band z) : ∃w,F.peak z w := by
  classical
  obtain ⟨T⟩ := F.rows A
  obtain ⟨x,hx,h⟩ := F.below A R
  have hD := (W _ hx h.le).resolve_left (fun e=>h.ne e.1)
  have ord := T.orient hx h hD.2.1
  obtain ⟨y,hy,hw⟩ := F.W_site A R W
  have fin : {x | S.LowSite z i β x ∧ F.W x}.Finite :=
    (zoneSites_finite R.one β).subset (fun _ h=>h.1)
  obtain ⟨p,hp,he⟩ := fin.toFinset.exists_min_image F.xi
    ⟨y,fin.mem_toFinset.mpr ⟨hy,hw⟩⟩
  let D := fin.toFinset.filter (fun x=>F.xi x=F.xi p)
  obtain ⟨w,h₁,h₂⟩ := D.exists_max_image F.yi ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hw,h₃⟩ := Finset.mem_filter.mp h₁
  have hw' := fin.mem_toFinset.mp hw
  refine ⟨w,hw',fun x ha hb=>?_⟩
  have hh := fin.mem_toFinset.mpr ⟨ha,hb⟩
  have l := h₃.trans_le (he x hh)
  refine ⟨l,?_⟩
  rcases l.lt_or_eq with lt|eq
  · exact T.nondecreasing ord hw'.1 hw'.2 ha hb lt
  exact h₂ x (Finset.mem_filter.mpr ⟨hh,eq.symm.trans h₃⟩)

end Diagonal
end LastForty

end Oda.Concrete.Smooth
