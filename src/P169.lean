import P168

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

theorem no_ten (L : F.Low z) (U : F.Ten z) : False := by
  obtain ⟨w,⟨hw,h₀⟩,mw⟩ := best (P:= -P) (Q:= -Q) R F.W (F.bottom_site A R L)
  obtain ⟨y,⟨hy,h₁⟩,my⟩ := best (P:= -P) (Q:= -Q) R F.Top0 (F.ten_site A R U)
  have E := F.choose_edge A R h₀ h₁ (fun _ h=>h.1) hw hy mw my
    (fun _ hx hz hn=>by
      have k := F.falling_cut A L hw h₀ hy h₁.1 hx hz hn
      rw [cut_neg,cut_neg]
      exact ⟨neg_lt_neg k.2,neg_lt_neg k.1⟩)
    (fun _ hx hz hn=>by
      have k := F.rising_cut A U hw h₀ hy h₁ hx hz hn
      rw [cut_neg,cut_neg]
      exact ⟨neg_lt_neg k.2,neg_lt_neg k.1⟩)
  have T := turn (F.cut_triad hw h₀.1 hy h₁.1)
  rw [←cut_neg,←cut_neg] at T
  obtain ⟨⟨x,hx,hz,l⟩,⟨u,hu,ht,v⟩⟩ := Edge36.zone_units R.one T E
  obtain ⟨j,k⟩ := F.roots L U h₀ h₁ hx hz hu ht l v
  obtain ⟨a,ha,hh⟩ := F.exchange.below A R
  change F.yi a<0 at hh
  have g := E.outer a ha
  have d : Q y=Q w := by unfold yi at j k;omega
  simp only [Diagonal.cut,AddMonoidHom.neg_apply,d,sub_self,zero_smul,sub_zero] at g
  unfold yi at j hh
  omega

/-- Case I of (124) is impossible for either assignment to the actual
smooth ambient bottom and its first section. -/
theorem caseI : False := by
  have out {o e r s : L4} {H P Q : L4 →+ ℤ}
      (G : Checker S i B X β o e r s H P Q m) (h : G.Fixed z) : False :=
    h.2.elim (G.no_ten A R h.1) (G.no_eleven A R h.1)
  rcases F.choice A with h|h|h|h
  · exact out F h
  · exact out F.refl h
  · exact out F.exchange h
  exact out F.exchange.refl h

end Checker
end LastForty

end Oda.Concrete.Smooth
