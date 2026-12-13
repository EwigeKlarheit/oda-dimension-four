import P164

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

theorem choose_edge {D : L4 → Prop} {U V' : L4 →+ ℤ}
    (h₀ : F.W w) (h₁ : D y) (D₁ : ∀x,D x→F.zi x=1)
    (hw : S.LowSite z i β w) (hy : S.LowSite z i β y)
    (mw : ∀x,S.LowSite z i β x → F.W x → V' x<V' w ∨ V' x=V' w ∧ U x≤U w)
    (my : ∀x,S.LowSite z i β x → D x → V' x<V' y ∨ V' x=V' y ∧ U x≤U y)
    (lo : ∀x,S.LowSite z i β x → F.zi x≤0 → ¬F.W x →
      Diagonal.cut H U w y w<Diagonal.cut H U w y x ∧
      Diagonal.cut H V' w y x<Diagonal.cut H V' w y w)
    (hi : ∀x,S.LowSite z i β x → 1≤F.zi x → ¬D x →
      Diagonal.cut H U w y x<Diagonal.cut H U w y w ∧
      Diagonal.cut H V' w y x<Diagonal.cut H V' w y w) :
    Edge36.Rope (S.zoneSites z i β) H (Diagonal.cut H U w y) (Diagonal.cut H V' w y) w y := by
  have eq := F.cut_edge h₀.1 (D₁ _ h₁)
  have e := h₀.1
  have f := D₁ _ h₁
  unfold zi at e f
  refine ⟨hw,hy,by omega,eq U,eq V',?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases le_or_gt (F.zi x) 0 with hz|hz
    · by_cases h : F.W x
      · have l := h.1
        unfold zi at l
        exact tied_cut _ _ _ _ (mw x hx h) (by omega)
      exact .inl (lo x hx hz h).2
    by_cases h : D x
    · have l := D₁ _ h
      unfold zi at l
      rw [←eq U,←eq V']
      exact tied_cut _ _ _ _ (my x hx h) (by omega)
    exact .inl (hi x hx hz h).2
  · obtain ⟨x,hx,h⟩ := F.below A R
    unfold zi at h
    exact ⟨x,hx,by omega⟩
  · obtain ⟨x,hx,h⟩ := F.flipZ.below A R
    rw [(F.flipZ_val _).1] at h
    unfold zi at h
    exact ⟨x,hx,by omega⟩
  · intro x hx h
    have hz : F.zi x<0 := by unfold zi;omega
    exact lo _ hx hz.le (fun hw=>hz.ne hw.1)
  intro x hx h
  have hz : 1<F.zi x := by unfold zi;omega
  rw [eq U,eq V']
  exact hi _ hx hz.le (fun h => hz.ne' (D₁ _ h))

end Checker
end LastForty

end Oda.Concrete.Smooth
