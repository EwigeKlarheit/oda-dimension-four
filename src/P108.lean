import P107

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
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R
include K

theorem unit_edge :
    ∃ w y P' Q', S.Triad i H e r (y-w) P' Q' ∧
      Edge35.Rope (S.zoneSites z i β) H P' Q' w y := by
  obtain ⟨w,⟨hw,h₀⟩,mw⟩ := best (P:=P) (Q:=Q) R F.W (F.W_site A R K.1)
  obtain ⟨y,⟨hy,h₁⟩,my⟩ := best (P:=P) (Q:=Q) R (F.Vtop p) (F.V_site A R p K)
  have eq := F.cut_edge h₀ h₁
  have e := h₀.1
  have f := (F.top_good p h₁).1
  unfold zi at e f
  refine ⟨w,y,_,_,F.cut_triad hw h₀ hy h₁,hw,hy,by omega,eq P,eq Q,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases le_or_gt (F.zi x) 0 with hz|hz
    · by_cases h : F.W x
      · have l := h.1
        unfold zi at l
        exact tied_cut _ _ _ _ (mw x hx h) (by omega)
      exact .inl (F.cut_low K A h₀ hy h₁ hx hz h).2
    rw [←eq P,←eq Q]
    by_cases h : F.Vtop p x
    · have l := (F.top_good p h).1
      unfold zi at l
      exact tied_cut _ _ _ _ (my x hx h) (by omega)
    have l := (F.cut_high K A hw h₀ h₁ hx hz h).2
    have := F.det.B;have := F.det.D
    exact .inl (by omega)
  · obtain ⟨x,hx,h⟩ := F.below A R
    unfold zi at h
    exact ⟨x,hx,by omega⟩
  · obtain ⟨x,hx,h⟩ := F.above A R p
    unfold zi at h
    exact ⟨x,hx,by omega⟩
  · intro x hx h
    have hz : F.zi x<0 := by unfold zi;omega
    exact F.cut_low K A h₀ hy h₁ hx hz.le (fun hw=>hz.ne hw.1)
  intro x hx h
  have hz : 1<F.zi x := by unfold zi;omega
  obtain ⟨u,v⟩ := F.cut_high K A hw h₀ h₁ hx hz.le (fun h=>hz.ne' (F.top_good p h).1)
  have := F.det.A;have := F.det.B;have := F.det.C;have := F.det.D
  omega

end Diagonal
end LastForty

end Oda.Concrete.Smooth
