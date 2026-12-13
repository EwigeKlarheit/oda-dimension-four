import P134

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
variable {E : F.Extreme (!β)} (K : F.Oriented z E) {p q l : ℝ} {y : L4}
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R
include K

open Tests39

theorem no_section (hp : 0<p) (hq : 0<q) (hr : 0≤p*c-q*d)
    (D : F.belt z p q l)
    (J : Turns (F.leftSites z) (asTone H) (asTone H o+1) (-F.scan p q l)) :
    False := by
  have h₁ : 0<p*a-q*b := by
    have d₀ : (0:ℝ)<d := by exact_mod_cast (show 0<d from F.det.D)
    have b₀ : (0:ℝ)<b := by exact_mod_cast (show 0<b from F.det.B)
    have he : (a:ℝ)*d-b*c=1 := by exact_mod_cast F.det.det
    apply pos_of_mul_pos_left (b:=(d:ℝ)) _ d₀.le
    linarith only [mul_nonneg hr b₀.le,congrArg (fun z:ℝ=>p*z) he,hp]
  obtain ⟨w,hw,hv⟩ := F.V_site A R E K
  let L := p*c-q*d+q*(b+(d:ℝ))+l
  have g (x : L4) (hx : Summit (F.leftSites z) (-F.scan p q l) x) :
      p*a-q*b≤(p*a-q*b)*(F.top E).xi x-(p*c-q*d)*(F.top E).yi x+(-L)*(F.top E).zi x := by
    have h := (F.left_summit K A R hp hq D hx).2 _ hw
    have he : F.val p q l w≤F.val p q l x := by
      rw [←F.val_opp,←F.val_opp];exact sub_le_sub h le_rfl
    rw [(F.top_coords E x).1];push_cast;unfold L
    linarith only [F.top_weight E hv h₁ hr he]
  have h (x : L4) (hx : x∈F.leftSites z) :
      a*(F.top E).xi x+c*(1-(F.top E).yi x)≤c*(F.top E).zi x := by
    rw [(F.top_coords E x).1]
    linarith only [(F.inverse_coords E x).1,hx.2]
  obtain ⟨⟨x,hx,k⟩,y,hy,j⟩ := J
  have e : (F.top E).zi x<0 := by
    rw [(F.top_coords E x).1]
    simp only [asTone_at] at k
    have u : H o+1<H x := by exact_mod_cast k
    unfold zi;omega
  have f : 0≤(F.top E).zi y := by
    rw [(F.top_coords E y).1]
    simp only [asTone_at] at j
    have u : H y≤H o+1 := by exact_mod_cast j
    unfold zi;omega
  obtain ⟨T⟩ := (F.top E).rows A
  exact T.impossible_section h₁ hr hx.1.1 hy.1.1 e f (g _ hx) (g _ hy) (h _ hx.1) (h _ hy.1)

end Diagonal
end LastForty

end Oda.Concrete.Smooth
