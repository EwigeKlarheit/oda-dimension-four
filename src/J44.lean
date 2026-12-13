import J43

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j k : I} {v w : V} {x y d : L4} {t : ℤ}


theorem reach_first (hi : S.level i v = 0) (h : S.narrowCost i v x)
    (hd : Site V 1 x) (hx : 2 ≤ S.sl i x) :
    ∃ y, Site V 1 y ∧ S.sl i y = 1 ∧ ∀ j, S.level j v = 0 → j ≠ i → S.sl j y = S.sl j x := by
  by_cases hn : ∀ j, S.level j v = 0 → j ≠ i → S.sl j x = 0
  · exact ⟨_,S.unit_site v i,S.first_main hi,fun j hj he =>
      (S.first_kept hj he).trans (hn _ hj he).symm⟩
  push Not at hn
  obtain ⟨j,hj,he,hk⟩ := hn
  have hh := h _ hj he
  have hu : S.sl j x = 1 := by have := (S.sl_iff _).mp hd j;omega
  refine ⟨_,S.slide_unit hi hj he hd (by omega) hu.ge (hh.2 hk),?_,?_⟩
  · rw [S.sl_add,S.first_main hi,S.coeff_zero hi he.symm,sub_zero]
  intro k hv hn
  rw [S.sl_add,S.first_kept hv hn]
  by_cases e : k=j
  · subst k;rw [S.coeff_unit hj,hu];omega
  rw [hh.2 hk k hv hn e,S.coeff_zero hv e,sub_zero]

theorem second_sample (hi : S.level i v = 0) {T : I → Prop} (ht : S.climb i T) :
    ∃ d, Site V 1 d ∧ S.sl i d = 2 ∧ S.narrowCost i v d ∧
      ∀ j, j ≠ i → S.level j v = 0 → T j → S.sl j d = 0 := by
  obtain ⟨x,hx,h₀,hc,h₁⟩ := rise_costs hi ht
  obtain ⟨y,hy,h₂,h₃⟩ := reach_first hi hc hx h₀
  have he := S.step_match (x:=y) (y:=x) hi (fun j hj hn => (h₃ _ hj hn).symm)
  have hd : Site V 1 (y+S.step v i) := by
    simpa only [one_smul] using S.segment hy hx he zero_le_one (show 1 ≤ S.sl i x-S.sl i y by omega)
  have hh (j) (hj : S.level j v = 0) (hn : j ≠ i) :
      S.sl j (y+S.step v i) = S.sl j x := by
    rw [S.sl_add,S.coeff_zero hj hn,sub_zero,h₃ _ hj hn]
  refine ⟨_,hd,by rw [S.sl_add,h₂,S.coeff_unit hi];omega,?_,fun j hn hj h =>
    (hh _ hj hn).trans (h₁ _ hn hj h)⟩
  intro j hj hn
  rw [hh _ hj hn]
  exact ⟨(hc _ hj hn).1,fun h k hk hk' he => (hh _ hk hk').trans ((hc _ hj hn).2 h k hk hk' he)⟩

end Oda.Concrete.Smooth

