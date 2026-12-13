import P37

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Grid
variable (F : Grid S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem west_site (W : F.Band z) :
    ∃ x, S.LowSite z i β x ∧ F.W x := by
  have h₁ := F.other A R 1 (by decide)
  have h₂ := F.other A R 2 (by decide)
  obtain ⟨x,hx,fit⟩ := A.opposite_fit R (a:=F.l 2) (b:=F.l 1)
    (F.inj.ne (by decide)) (h₁.trans h₂.symm)
  rw [h₂,Bool.not_not] at hx
  have h := A.fit_low R (F.rise A R) (show H (X (F.l 2))=H o by
    rw [F.p2,map_add,F.axes.nf,add_zero]) fit
  rcases W _ hx (sub_nonpos.mpr h) with hp|hd
  · exact ⟨x,hx,hp⟩
  have h₃ := fit.2 (F.l 1) (F.inj.ne (by decide))
  rw [←(A.hit _).eq] at h₃
  let G := asTone (N (F.l 1))
  have eq (u : Fin 8) (hu : 1≠u) : G (X (F.l u)) ≤ G (X (F.l 1)) :=
    Int.cast_le.mpr (F.strict A 1 u hu).le
  have h₄ := F.lower (fit.1.trans (F.origin A).symm) hd
    (F.cone (eq 0 (by decide)) (eq 3 (by decide)) (eq 5 (by decide)))
  exact (h₃.not_ge (Int.cast_le.mp h₄)).elim

theorem away (W : F.Band z) {G : Tone} (hl : S.Loud i G)
    (hy : Summit (S.zoneSites z i β) (-G) x) (hx : F.D x) :
    ∃ l, G (X (F.l 1))<G (X l) := by
  by_contra! h
  have hc := F.cone (h (F.l 0)) (h (F.l 3)) (h (F.l 5))
  have hs (x) (hx : S.LowSite z i β x) := (Zone.shelf hx).trans (F.origin A).symm
  have hne := F.lower (hs x hy.1) hx hc
  obtain ⟨w,hw,hw'⟩ := F.west_site A R W
  have hsw := F.west (hs w hw) hw' hc.1 hc.2.1
  have le (y) (h : S.LowSite z i β y) : G x ≤ G y := neg_le_neg_iff.mp (hy.2 _ h)
  rw [F.p1,map_add] at hne
  have he : G e=0 := by linarith only [hne,hsw,hc.1,hc.2.1,le w hw]
  have hr : G r=0 := by linarith only [hne,hsw,hc.2.1,he,le w hw]
  have hv : G s<0 := by
    have hq := hc.2.2
    rw [hr,mul_zero] at hq
    apply lt_of_le_of_ne hq
    intro hv
    obtain ⟨u,hu,hne⟩ := hl
    have eq := congrArg G (F.axes.expand _ hu)
    simp only [map_add,map_zsmul,he,hr,hv,smul_zero,add_zero] at eq
    exact hne eq
  obtain ⟨y,hy,hk⟩ := F.above A R β
  have hh := le y hy
  rw [F.value G (hs y hy),he,hr,mul_zero,mul_zero,add_zero,add_zero] at hh
  have p : 0 < F.zi y := by unfold zi;omega
  exact (add_lt_of_neg_right (G o) (mul_neg_of_pos_of_neg (Int.cast_pos.mpr p) hv)).not_ge
    ((by simpa only [he,add_zero] using hne : G o≤G x).trans hh)

end Grid
end LastForty

end Oda.Concrete.Smooth
