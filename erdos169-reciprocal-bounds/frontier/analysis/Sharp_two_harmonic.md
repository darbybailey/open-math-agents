# A sharp two-harmonic inequality for the uniform-phase case

Let N=W₂(k)−1 and let c be a critical sign coloring on N sites. For a possibly varying frequency α write L=|N⁻¹Σc(n)e(αn)| and T=|N⁻¹Σc(n)e(3αn)|, with e(x)=exp(2πix). Set R=f(k)/log W₂(k). The [companion proof](Harmonic_profile.md) supplies a bounded real phase profile h after passage to subsequences. In the uniform-phase case, if B is its essential supremum in absolute value, the arithmetic transfer gives liminf R ≥ max{1+B/2,(1+B)/(2(1−B))}. In the nonuniform case it gives liminf R ≥ (1+ℓ)/(1−ℓ) when L→ℓ. All conclusions here use that project transfer.

## The exact cost of suppressing the third harmonic

Fix 0≤r≤1/3. Suppose along a sequence that L→ℓ>0 and limsup T/L≤r. Let s₀=sin(7π/18) and let s be the unique root in [s₀,1] of

    8s³ − (6+6r)s + 3r−1 = 0.

In the uniform-phase case, necessarily

    B ≥ πℓ / [2(2s−1)].

This estimate is sharp among real bounded profiles with these two Fourier constraints. Sharpness refers to profiles on the circle, without imposing arithmetic-progression avoidance.

To prove the estimate, align the first harmonic so that its real part is ℓ. Put λ=1/(4s²−1) and g(u)=cos u+λ cos 3u on the circle with uniform probability measure. On [0,π/2], g is positive up to the angle t=arcsin s and negative thereafter, by the identity g=cos u·(1−3λ+4λ cos²u). Endpoints and roots have measure zero. Reflection and half-turn symmetry give

    a = ∫ sign(g) cos u = (2/π)(2s−1),
    d = ∫ sign(g) cos 3u = (2/(3π))(6s−8s³+1).

The defining cubic is exactly d=−ra. At r=0, sin(3·7π/18)=−1/2 gives the endpoint s₀. The cubic is increasing throughout [s₀,1] since its derivative is 24s²−6−6r>0, and its signs at the two endpoints bracket zero. Thus ∫|g|=a+λd=a(1−λr). The first harmonic and the bound on the third imply ∫hg ≥ ℓ(1−λr). Since λr<1, division gives B≥ℓ/a. The profile h=(ℓ/a)sign(g) has first harmonic ℓ and third harmonic −rℓ, both real, and attains the bound whenever ℓ≤a. If ℓ>a no profile with |h|≤1 is feasible.

## Consequence for Erdős 169

If limsup T/L≤r and

    liminf L ≥ 6(2s−1)/(5π),

then liminf f(k)/log W₂(k) ≥ 2 along the same sequence. In the uniform case the profile inequality gives B≥3/5. In the nonuniform case ℓ≥6(2s₀−1)/(5π)>1/3, since s₀>15/16 (evaluate 8x³−6x−1 at 15/16) and π<22/7. Each case gives the required factor by the corresponding transfer above. Apply the argument to convergent subsequences of L.

When T tends to zero and L has positive lower limit, the sufficient first-harmonic threshold is

    6(2 sin(7π/18)−1)/(5π) = 0.3359004193877… .

At r=1/3 it is 6/(5π)=0.3819718634…. The hypotheses concern a sequence of critical colorings as k grows. No occurrence of these hypotheses for arbitrarily large k or comparison tending to infinity is established here.
