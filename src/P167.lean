import P166

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}

namespace Checker
variable (F : Checker S i B X β o e r s H P Q m)

open Diagonal
variable {y u : L4}
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem no_eleven (L : F.Low z) (U : F.Eleven z) : False := by
  obtain ⟨w,⟨hw,h₀⟩,mw⟩ := best (P:=Q) (Q:=P) R F.W (F.bottom_site A R L)
  obtain ⟨y,⟨hy,h₁⟩,my⟩ := best (P:=Q) (Q:=P) R F.Top1 (F.eleven_site A R U)
  have E := F.choose_edge A R h₀ h₁ (fun _ h=>h.1) hw hy mw my
    (fun _ hx hz hn=>F.falling_cut A L hw h₀ hy h₁.1 hx hz hn)
    (fun _ hx hz hn=>by
      have := F.dropping_cut A U hw h₀ hy h₁ hx hz hn
      omega)
  have T := switch (F.cut_triad hw h₀.1 hy h₁.1)
  obtain ⟨x,hx,hz,hp⟩ := (Edge36.zone_units R.one T E).2
  have hh : 1<F.zi x := by have := h₁.1;unfold zi at *;omega
  have k := F.dropping_cut A U hw h₀ hy h₁ hx hh.le (fun h=>hh.ne' h.1)
  rw [E.q] at hp
  omega

end Checker
end LastForty

end Oda.Concrete.Smooth
