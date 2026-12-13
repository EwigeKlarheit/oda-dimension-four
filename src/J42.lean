import J41

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j k : I} {v w : V} {x y d : L4} {t : ℤ}


def firstSite (S : Smooth V I) (v : V) (i : I) := v.val + S.step v i

omit [Fintype I] in
theorem first_main (S : Smooth V I) (hi : S.level i v = 0) :
    S.sl i (S.firstSite v i) = 1 := by
  rw [firstSite,S.sl_add,S.coeff_unit hi, show S.sl i v = 0 from hi];omega

omit [Fintype I] in
theorem first_kept (S : Smooth V I) (hj : S.level j v = 0) (hne : j ≠ i) :
    S.sl j (S.firstSite v i) = 0 := by
  rw [firstSite,S.sl_add,S.coeff_zero hj hne,sub_zero];exact hj

omit [Fintype I] in
theorem two_chart (S : Smooth V I) (hi : S.level i v = 0) (hj : S.level j v = 0)
    (hne : j ≠ i) (h : ∀ r, S.level r v = 0 → r ≠ i → r ≠ j → S.sl r x = 0) :
    x = v.val + S.sl i x • S.step v i + S.sl j x • S.step v j := by
  apply S.sl_ext v;intro r hr
  rw [S.sl_shift,S.sl_shift,show S.sl r v=0 from hr]
  by_cases h₁ : r=i
  · subst r;rw [S.coeff_unit hi,S.coeff_zero hi hne.symm];ring
  by_cases h₂ : r=j
  · subst r;rw [S.coeff_zero hj hne,S.coeff_unit hj]; ring
  rw [S.coeff_zero hr h₁,S.coeff_zero hr h₂,h _ hr h₁ h₂];ring

theorem slide_unit (S : Smooth V I) (hi : S.level i v = 0) (hj : S.level j v = 0)
    (hne : j ≠ i) (hx : Site V 1 x) (hx₁ : 1 ≤ S.sl i x) (hx₂ : 1 ≤ S.sl j x)
    (h : ∀ r, S.level r v = 0 → r ≠ i → r ≠ j → S.sl r x = 0) :
    Site V 1 (S.firstSite v i + S.step v j) := by
  obtain ⟨w,n,k,hn,hw,hk,hw',he⟩ := S.climb_edge hj
  have ha := S.base_edge hi ((S.level_zero _ _).mp hj) hne hw
  let d := S.firstSite w i
  let m := S.sl j d
  have hd : Site V 1 d := S.unit_site w i
  have hes : d = S.firstSite v i + m • S.step v j := by
    have hb := S.step_match (x:=S.firstSite v i) (y:=d) hj (by
      intro r hr h'
      by_cases h₁ : r=i
      · subst r;exact (S.first_main ha).trans (S.first_main hi).symm
      exact (S.first_kept (S.base_edge hr ((S.level_zero _ _).mp hj) (Ne.symm h') hw) h₁).trans
        (S.first_kept hr h₁).symm)
    rw [S.first_kept hj hne,sub_zero] at hb;exact hb
  have hm : 1 ≤ m := by
    have h₃ : 0 ≤ m := (S.sl_iff _).mp hd _
    by_contra! hn'
    have ht : S.sl k d = 0 := S.first_kept hw' (show k ≠ i by rintro rfl;omega)
    rw [hes,show m=0 by omega,zero_smul,add_zero,firstSite,S.sl_add,show S.sl k v=n from hk] at ht
    have hu := (S.sl_iff _).mp hx k
    have hm' := S.two_chart hi hj hne h
    rw [hm',S.sl_shift,S.sl_shift,he,show S.sl k v=n from hk,show S.row k (S.step v i)=n by omega] at hu
    have := le_mul_of_one_le_left (show 0 ≤ n by omega) hx₁
    omega
  simpa only [one_smul] using S.segment (S.unit_site v i) hd hes zero_le_one hm

end Oda.Concrete.Smooth

