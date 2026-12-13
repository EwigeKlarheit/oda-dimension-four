import P44

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty.Grid
open Oda.Exterior.CaseII
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}
variable (F : Grid S i B X β o e r s H P Q 1 0 m 1)
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem spread (a : L4) (ha : S.row i a=0) (ne : H a≠0)
    (h₀ : 0<F.test N 0 a) (h₃ : 0<F.test N 3 a)
    (h₅ : 0<F.test N 5 a) (h₇ : 0<F.test N 7 a) : False := by
  have hd : embed a≠0 := by
    intro e
    have he := extend_at H a
    rw [e,map_zero] at he
    exact ne (Int.cast_eq_zero.mp he.symm)
  obtain ⟨⟨j,hj⟩,hn⟩ := A.aim R β (embed a) hd (by rw [normal,extend_at,ha,Int.cast_zero])
  change extend (N j) (embed a)<0 at hn
  rw [extend_at] at hn
  have he : Function.Surjective F.l := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨F.inj,by rw [Fintype.card_fin,A.card R]⟩ |>.2
  obtain ⟨k,rfl⟩ := he j
  change F.test N k a < 0 at hn
  by_cases hc : k≠0 ∧ k≠3 ∧ k≠5 ∧ k≠7
  · have h := F.other A R k hc
    rw [hj] at h
    cases β <;> contradiction
  push Not at hc
  have : k=0 ∨ k=3 ∨ k=5 ∨ k=7 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact hn.not_ge h₀.le
  · exact hn.not_ge h₃.le
  · exact hn.not_ge h₅.le
  exact hn.not_ge h₇.le

/-- Generate (154) from the actual contacts. The final slope test
is the separating direction form of positive spanning. -/
theorem slopes :
    ∃ a b u v w l p q : ℝ, F.Slopes z a b u v w l p q ∧
      (a<m → b<m → v<u → w<l → False) := by
  obtain ⟨p,q,hp,hq,h₀,lo⟩ := F.lo_test A
  obtain ⟨u,v,hu,hv,h₃,ten⟩ := F.ten_test A
  obtain ⟨l,w,hl,hw,h₅,one⟩ := F.exchange.ten_test A
  obtain ⟨a,b,ha,hb,hs,h₇,hi⟩ := F.hi_test A
  refine ⟨a,b,u,v,w,l,p,q,⟨ha,hb,hs,hu,hv,hw,hl,hp,hq,lo,ten,one,hi⟩,?_⟩
  intro ha hb h₁ h₂
  have eq := h₅ h₂
  rw [add_comm s r] at eq
  exact F.spread A R (-(r+s)) (by rw [map_neg,map_add,F.axes.rf,F.axes.rg];norm_num)
    (by rw [map_neg,map_add,F.axes.nf,F.axes.ng];norm_num) h₀ (h₃ h₁) eq (h₇ ha hb)

end LastForty.Grid

end Oda.Concrete.Smooth
