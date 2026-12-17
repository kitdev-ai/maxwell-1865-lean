# Maxwell 1865, equations (A)–(H): sign check against the printed page

Paper: J. Clerk Maxwell, "A Dynamical Theory of the Electromagnetic Field",
Phil. Trans. R. Soc. Lond. 155 (1865), pp. 459–512; Part III, §§ 53–75, pp. 480–486.

Checked 2026-12-17. Every sign in the table in section 3 was read by eye from page
images (not from OCR and not from a transcription).

## 1. Verdict

- **The two signs are in the printed paper. They are not transcription errors.**
  Equation (F) is printed `P = −ρp, Q = −ρq, R = −ρr` and equation (G) is printed
  `e + df/dx + dg/dy + dh/dz = 0`, both on p. 485. Two independent physical copies of
  the 1865 printing agree, the 1890 *Scientific Papers* reprint (vol. 1, p. 561)
  repeats both unchanged, and Wikisource transcribes them faithfully.
- **All 20 equations (A)–(H) on Wikisource match the print in every sign and term.**
- **Finding (1) (charge frozen, div J = 0) is a real property of the printed system.**
  It is not resolved by Maxwell's conventions. Maxwell defines `e` as "free positive
  electricity" and `p, q, r` as the electricity "transmitted", and adds `df/dt` to `p`
  in (A). With those definitions (A), (G), (H) cannot all hold with physical meaning.
- **Finding (2) (Joule heating with the wrong sign) is a real property of the printed
  system.** Maxwell's own gloss of (F) is "the relation between an electric current,
  and the electromotive force which produces it" (p. 465), so `P` in (F) is not a
  reaction or resisting force. Elsewhere in the same paper he writes Ohm's law with
  the positive sign (p. 469 eq. (4); p. 510, `pρ = P − dF/dt`).
- **No choice of sign convention makes the printed twenty equations all correct**
  (proof in section 6). A convention in which `p` and `e` both measure *negative*
  electricity makes (D)–(H) correct, but then (A) is wrong; the paper uses both
  blocks.
- **Maxwell reversed both signs himself in the *Treatise* (1873)**, vol. 2, arts.
  609 and 612, pp. 232–233: `𝔎 = C𝔈` (conduction) and `ρ = df/dx + dg/dy + dh/dz`.
- **Recommended repair for the formalisation:** `P = +ρp` (etc.) and
  `e = +(df/dx + dg/dy + dh/dz)`. With those two changes (H) becomes a consequence
  of (A), (C), (G), and Joule heating has the right sign.

## 2. Sources examined

| Source | What it is | How it was read |
|---|---|---|
| Wikimedia Commons, `File:A Dynamical Theory of the Electromagnetic Field.pdf` | Scan of the 1865 Phil. Trans. printing, 54 pages, 200-dpi JPEG page images. PDF page n = printed page 458 + n. This is the file Wikisource proofreads against. | All of Part III by eye, full pages and 2x crops; also pp. 465, 469, 490–491, 493, 495–496, 500, 504, 510 |
| archive.org `dynamicaltheoryo00maxw` | A second physical copy of the 1865 printing (Smithsonian Libraries, Dibner/Burndy offprint), colour JP2 scans. Leaf N = printed page N + 452. | pp. 480, 482–486, 490–491, 494–495, 504, 510 by eye; pp. 484–485 at full resolution |
| archive.org `scientificpapers01maxw` | *The Scientific Papers of James Clerk Maxwell*, ed. W. D. Niven, vol. 1 (1890; Dover reprint scan). The paper is pp. 526–597. Leaf = page + 54. | pp. 554–562, 567–569, 573–575, 586–587, 594–595 by eye |
| archive.org `electricandmagne02maxwrich` | *A Treatise on Electricity and Magnetism*, 1st ed. 1873, vol. 2 | pp. 232–233 by eye |
| en.wikisource, `Page:A Dynamical Theory of the Electromagnetic Field.pdf/22…52` | Raw wikitext of the transcription | Compared equation by equation with the images |
| archive.org `philtrans00041514`, `jstor-108892` | Other PDFs of the 1865 printing | Used only for OCR text search. Both use JBIG2 compression, which can substitute look-alike glyphs, so no sign was taken from them. |

The Royal Society's own PDF (doi 10.1098/rstl.1865.0008) was not downloaded; the
Commons and Smithsonian scans are independent images of the same printing.

## 3. The twenty equations

Notation: Maxwell writes `d` for partial derivatives. `(p,q,r)` conduction current,
`(p′,q′,r′)` total current, `(f,g,h)` electric displacement, `(P,Q,R)` electromotive
force, `(F,G,H)` electromagnetic momentum (vector potential), `(α,β,γ)` magnetic
force, `Ψ` electric potential, `e` free electricity, `k` electric elasticity,
`ρ` specific resistance, `μ` magnetic inductive capacity. Modern forms are in
Maxwell's electromagnetic units (hence the 4π in (C)).

"Match" compares the Wikisource wikitext with the printed 1865 page. The 1890 reprint
has the same signs in all twenty (pages: (A) 554, (B) 556, (C) 557, (D) 559, (E) 560,
(F), (G), (H) 561).

| # | Eq. | Printed 1865 (page) | Wikisource | Match | Modern meaning |
|---|---|---|---|---|---|
| 1 | (A) | `p′ = p + df/dt` (p. 480) | same | match | Total current: J_tot = J + ∂D/∂t, x-component |
| 2 | (A) | `q′ = q + dg/dt` (p. 480) | same | match | same, y |
| 3 | (A) | `r′ = r + dh/dt` (p. 480) | same | match | same, z |
| 4 | (B) | `μα = dH/dy − dG/dz` (p. 482) | same | match | μH = ∇×A, i.e. B = ∇×A, x |
| 5 | (B) | `μβ = dF/dz − dH/dx` (p. 482) | same | match | same, y |
| 6 | (B) | `μγ = dG/dx − dF/dy` (p. 482) | same | match | same, z |
| 7 | (C) | `dγ/dy − dβ/dz = 4πp′` (p. 482) | same | match | Ampère's law with total current: ∇×H = 4πJ_tot, x |
| 8 | (C) | `dα/dz − dγ/dx = 4πq′` (p. 482) | same | match | same, y |
| 9 | (C) | `dβ/dx − dα/dy = 4πr′` (p. 482) | same | match | same, z |
| 10 | (D) | `P = μ(γ dy/dt − β dz/dt) − dF/dt − dΨ/dx` (p. 484) | same | match | E = v×B − ∂A/∂t − ∇Ψ on a conductor moving with velocity v, x |
| 11 | (D) | `Q = μ(α dz/dt − γ dx/dt) − dG/dt − dΨ/dy` (p. 484) | same | match | same, y |
| 12 | (D) | `R = μ(β dx/dt − α dy/dt) − dH/dt − dΨ/dz` (p. 484) | same | match | same, z |
| 13 | (E) | `P = kf` (p. 485) | same | match | E = kD, i.e. D = εE (k = 4πv² in air, eq. (46)), x |
| 14 | (E) | `Q = kg` (p. 485) | same | match | same, y |
| 15 | (E) | `R = kh` (p. 485) | same | match | same, z |
| 16 | (F) | **`P = −ρp`** (p. 485) | `P = −ρp` | match | Ohm's law. Modern form is E = +ρJ; **printed sign is opposite**, x |
| 17 | (F) | **`Q = −ρq`** (p. 485) | `Q = −ρq` | match | same, y |
| 18 | (F) | **`R = −ρr`** (p. 485) | `R = −ρr` | match | same, z |
| 19 | (G) | **`e + df/dx + dg/dy + dh/dz = 0`** (p. 485) | same | match | Gauss's law. Modern form is ∇·D = ρ_free; **printed form is e = −∇·D** |
| 20 | (H) | `de/dt + dp/dx + dq/dy + dr/dz = 0` (p. 485) | same | match | Continuity: ∂ρ/∂t + ∇·J = 0 |

Notes on the print:

- The page carrying (D) is printed with the page number "485"; it is really p. 484
  (it falls between 483 and the true 485). Both 1865 copies show the misprint; the
  Commons copy has it corrected by hand.
- On p. 482 the no-current condition above (C) is printed `dy − dβ/dz = 0` with the
  numerator `dγ` missing. The 1890 reprint has `dγ/dy − dβ/dz = 0`. Wikisource
  reproduces the defect.
- On p. 484 the text before (D) cites "the equations of Magnetic Force (8)"; the
  sense requires "(B)". Wikisource prints "(B)".
- The 1890 reprint carries no editorial footnote on (F) or (G).

## 4. Maxwell's stated conventions (1865 page numbers)

Current and displacement:

- § 54, p. 480: "An electrical current consists in the transmission of electricity
  from one part of a body to another. Let the quantity of electricity transmitted in
  unit of time across unit of area perpendicular to the axis of x be called p, then p
  is the component of the current at that place in the direction of x."
- § 55, p. 480: "Electrical displacement consists in the opposite electrification of
  the sides of a molecule or particle of a body which may or may not be accompanied
  with transmission through the body. Let the quantity of electricity which would
  appear on the faces dy.dz of an element dx, dy, dz cut from the body be f.dy.dz,
  then f is the component of electric displacement parallel to x."
- § 55, p. 480: "The variations of the electrical displacement must be added to the
  currents p, q, r to get the total motion of electricity".
- § 70, p. 486 (list of the twenty variables): p, q, r are the "Current due to true
  conduction".

Electromotive force:

- § 56, p. 480: "Let P, Q, R represent the components of the electromotive force at
  any point. Then P represents the difference of potential per unit of length in a
  conductor placed in the direction of x at the given point."
- p. 483, eq. (35): `P = −dF/dt − dΨ/dx`; Ψ "represents the electric potential".
  So P points from high to low potential, the modern direction of E.

Near (E), (F), (G), (H), all on p. 485:

- § 66: "if k is the ratio of the electromotive force to the electric displacement,
  we may write the Equations of Electric Elasticity".
- § 67: "When an electromotive force acts on a conductor it produces a current of
  electricity through it. This effect is additional to the electric displacement
  already considered. ... if ρ is the specific resistance referred to unit of
  volume, we may write the Equations of Electric Resistance".
- § 68: "Let e represent the quantity of free positive electricity contained in unit
  of volume at any part of the field, then, since this arises from the
  electrification of the different parts of the field not neutralizing each other,
  we may write the Equation of Free Electricity".
- § 69: "If the medium conducts electricity, then we shall have another condition,
  which may be called, as in hydrodynamics, the Equation of Continuity".

The summary in the introduction, § 18, p. 465:

- "(E) The relation between electric displacement, and the electromotive force which
  produces it."
- "(F) The relation between an electric current, and the electromotive force which
  produces it."
- "(G) The relation between the amount of free electricity at any point, and the
  electric displacements in the neighbourhood."
- "(H) The relation between the increase or diminution of free electricity and the
  electric currents in the neighbourhood."

So Maxwell does **not** describe (F) as the force "required to overcome resistance"
or as a reaction: (E) and (F) are described in identical words, the same P produces
both the displacement and the current, and (E) has a plus sign where (F) has a
minus. Nothing in the text announces that `e` or `p` is reckoned negative.

## 5. How Maxwell uses these equations elsewhere in the paper

Places where Ohm's law appears with the **positive** sign (contradicting (F)):

- Part II, § 24–26, p. 469: "R the resistance, then Rx will be the resisting force.
  In steady currents the electromotive force just balances the resisting force";
  eq. (4) `ξ = Rx + d/dt(Lx + My)`.
- Part VII, § 115, p. 510: "When a uniform electromotive force P arising from any
  cause acts on a cylindrical wire of specific resistance ρ, we have
  `pρ = P − dF/dt`", and "When t = ∞, p = P/ρ".

Places where (F), (G), (H) are used **as printed**:

- Part V, § 86, p. 495 (stratified condenser): "Then by equations (G) and (H),
  `e₁ = −f₁, de₁/dt = −p₁; e₂ = f₁ − f₂, de₂/dt = p₁ − p₂`" (51); "But by equations
  (E) and (F), `Ψ₁ − Ψ₂ = a₁k₁f₁ = −r₁p₁`" (52). In § 88 this gives
  `a₁k₁f₁ = −r₁ df₁/dt` and an exponentially decaying `f₁` (p. 496), which is the
  physical answer. Here (G) and (H) give `p₁ = +df₁/dt` in the open circuit, the
  opposite of what (A) gives (`p + df/dt = 0`), and the minus sign of (F) cancels
  that reversal.
- Part VI, § 106, p. 504 (absorption of light in a conductor):
  `d²G/dx² = −4πμ(q′) = −4πμ(df/dt + q)` "by (A)", then
  `d²G/dx² = +4πμ((1/k) d²G/dt² − (1/ρ) dG/dt)` "by (E) and (F)" (95). This follows
  exactly from (A)–(E) with (F) as printed. With the correct Ohm's law the last term
  would be `+(1/ρ) dG/dt`. Equation (95) is anti-damped. Maxwell's solution (96),
  `G = e^(−px) cos(qx + nt)`, is a wave travelling toward −x whose amplitude falls
  off toward +x, so the wrong sign is hidden and the absorption coefficient (97)–(98)
  comes out with the right magnitude. (The print has `df/dt` where `dg/dt` is meant.)

Places where the sign of `e` shows through:

- Part IV, § 79, p. 490: electrostatic energy "`½Σ{Ψ(df/dx + dg/dy + dh/dz)}dV`, or
  by the equation of Free Electricity (G), p. 485, `−½Σ(Ψe)dV`" (negative for a
  system of like charges).
- § 79, p. 491: force `X = e₂ dΨ₁/dx = −P₁e₂`, while the text says "an electrified
  body is urged in the direction of the electromotive force". Then (43)
  `Ψ₁ = (k/4π)(e₁/r)` and (44) repulsion `(k/4π) e₁e₂/r²`: a second sign slip
  between (43) and (44) restores Coulomb repulsion.
- Part V, § 83, p. 493, eq. (48): `dΨ/dx = kf`, which contradicts (D) with (E)
  (`−dΨ/dx = kf`).

Summary: (D), (E), (F), (G), (H) form a block that Maxwell uses consistently for
condensers and absorption; (A)–(E) form the block used for light. The two blocks
disagree about the sign of `p` and `e` relative to `f`.

## 6. Can a sign convention rescue all twenty equations? No.

Suppose each of Maxwell's symbols equals its modern counterpart up to a fixed sign:
`X_Maxwell = s_X · X_modern`, `s_X = ±1`. Each printed equation is a correct law
only if:

| Equation | Condition |
|---|---|
| (A) | s_p′ = s_p = s_f |
| (B) | s_α = s_F |
| (C) | s_α = s_p′ |
| (D) | s_P = s_α = s_F = s_Ψ |
| (E) | s_P = s_f |
| (F) as printed | s_P = −s_p |
| (G) as printed | s_e = −s_f |
| (H) | s_e = s_p |

- (A) and (E) give s_p = s_f = s_P, and (F) requires s_P = −s_p. Contradiction.
  ((A), (C), (D) give s_p = s_P by a second route.)
- (A) gives s_p = s_f; (G) gives s_e = −s_f; (H) gives s_e = s_p. Contradiction.

Minimal conflicting sets: {A, E, F}, {A, C, D, F} and {A, G, H}. Every one contains
(A). The possible repairs are therefore:

1. Change (F) and (G): `P = ρp`, `e = div f`. All signs become +1. This is what
   Maxwell did in the *Treatise*, and it agrees with "free positive electricity",
   with § 115 and with Part II.
2. Change (A) only, to `p′ = −p + df/dt`, and read `p` and `e` as negative
   electricity. This is algebraically consistent but contradicts "must be added"
   (p. 480), "free positive electricity" (p. 485), § 106 and § 115.

## 7. The two findings

**(1) Frozen charge.** Confirmed for the printed system. The divergence of (C) is
identically zero, so `div(p′,q′,r′) = 0`. By (A), `div p + d/dt div f = 0`. By (G)
as printed, `div f = −e`, so `div p = de/dt`. By (H), `div p = −de/dt`. Hence
`de/dt = 0` and `div p = 0`. With the corrected (G), (H) is instead a consequence
of (A), (C), (G), and the system is no longer over-determined. This is a genuine
inconsistency between Maxwell's verbal definitions and his printed signs. The
secondary literature attributes it to an inconsistent treatment of charge (Arthur
2013), and Duhem (1902) reads the `e` of (G) as the fictitious polarization charge
of Poisson and Mossotti, for which `e = −div f` is the correct relation.

**(2) Joule heating.** Confirmed for the printed system. With (A)–(E), the work done
by the field on the conduction current is `Pp + Qq + Rr`, and (F) as printed makes
this `−ρ(p² + q² + r²)`. Maxwell's own text does not support reading `P` in (F) as
a resisting force. Equation (95) on p. 504 shows the resulting anti-damping in
print. It is a sign error relative to (A)–(E). It is internally consistent with (G)
and (H) as printed, which is presumably why it survived (this last point is my
inference, not something Maxwell or the literature I read states).

## 8. Origin and later correction

- **1862.** In "On Physical Lines of Force", Part III (read in *Scientific Papers*
  vol. 1, pp. 495–497): (105) `R = −4πE²h`; (112)
  `p = (1/4π)(dγ/dy − dβ/dz − (1/E²) dP/dt)`; (113) continuity; (115)
  `e = (1/4πE²)(dP/dx + dQ/dy + dR/dz)`. With `P = −4πE²f` (119), eq. (115) is
  `e = −div f`. In 1862 the set is consistent because displacement has the opposite
  sign to the electromotive force. In 1865 Maxwell changed that sign in (E) and (A)
  (`P = kf`, `+df/dt`) and left the relation between `e` and `f` as it was. This is
  the documentary origin of (G).
- **1865 proofs.** Cranefield's note on Maxwell's corrected page proofs (Annals of
  Science, 1954, read from OCR text) lists typographical and stylistic corrections
  and a change to the passage on div A. It reports no change to (F) or (G).
- **1873.** *Treatise*, vol. 2, arts. 608–612, pp. 232–233: (F) `𝔇 = (1/4π)K𝔈`; (G) `𝔎 = C𝔈`
  ("Equation of Conductivity"); (H*) `u = p + df/dt`; (J)
  `ρ = df/dx + dg/dy + dh/dz`. Both signs are reversed relative to 1865.
- **1890.** Niven's edition corrects some slips (for example p. 594 prints
  `(P − dT/dt)` where 1865 p. 510 prints `(P + dT/dt)`, and restores the missing
  `dγ` on p. 557) but leaves (F), (G), (43), (48), (51), (52), (95) as in 1865.

## 9. Wikisource deviations from the print (none in (A)–(H))

- p. 484: "(8)" silently emended to "(B)"; "lenghtening" (typo).
- p. 491: third line of the force equations reads `X = e₂ dΨ₁/dz = −R₁e₂`; the print
  has `Z = …`. Also "bodies e₂, e₂" for "e₁, e₂".
- p. 504, eq. (97): Wikisource has `p = (4πμ/ρ)(n/q) = (2πμ/ρ)(V/i)`; the print has
  `p = (2πμ/ρ)(n/q) = (2πμ/ρ)(V/i)`.
- Wikisource copies the print's own slips faithfully (`df/dt` in § 106, the missing
  `dγ` on p. 482, `(P + dT/dt)` on p. 510).

## 10. Secondary literature

Read directly:

- J. W. Arthur, "The Evolution of Maxwell's Equations from 1862 to the Present Day",
  IEEE Antennas and Propagation Magazine 55(3), 2013, pp. 61–81 (author's corrected
  copy). Renders (G) as `ρ_free + ∂ₓDₓ + ∂ᵧDᵧ + ∂_zD_z = 0` and says: "Note that
  there was an inconsistency in his treatment of charge, so that the sign of ρ_free
  in equation (G) is wrong." On the *Treatise*: "he did fix the sign error in
  equation (G)!" The Fig. 2 caption asks whether the momentum analogy "prompted the
  problem with the signs of e in equations (F) and (C)" (so printed; (F) and (C) do
  not contain `e`).
- M. Longair, "'…a paper …I hold to be great guns': a commentary on Maxwell (1865)",
  Phil. Trans. R. Soc. A 373:20140473 (2015). Transcribes (F) as `E = −ϱJ` and (G)
  as `ρ_e + ∇·D = 0` without comment on either sign, and reproduces (95) with
  `−(1/ϱ)`.
- P. Duhem, *Les théories électriques de J. Clerk Maxwell* (1902), read from the
  archive.org OCR text. P. 66: `e` is the fictitious density equivalent to the
  dielectric polarization, and (G) is Poisson's relation as extended by Mossotti.
  Pp. 83–87: the sign errors in (43)/(44) and (48). Pp. 119–121: the *Treatise*
  reverses the sign, and only then is the total current closed. Duhem does not
  discuss the sign of (F).
- English Wikipedia, "A Dynamical Theory of the Electromagnetic Field" and its talk
  page: (G) "as printed in the 1865 paper, requires his e to mean minus the charge
  density ... whereas his equation (H) requires his e to mean plus the charge
  density"; cites Arthur. The article lists (F) with a positive sign and no remark.
- R. Karam et al., Science & Education (2014): general historiography only.

I found no source that states outright that the sign of (F) is wrong; it is either
reproduced (Longair) or silently made positive (Wikipedia).

Not obtained, so nothing is claimed about them: Siegel (1991), Darrigol (2000),
Buchwald (1985), Bromberg (1967–68), Chalmers (1973–75), Simpson (1997), Hon and
Goldstein, Jackson and Okun (2001).

## 11. Limits of this check

- Read by eye from images: all of Part III in the Commons copy; pp. 480–486 in the
  Smithsonian copy; pp. 554–561 of the 1890 reprint; the later passages quoted in
  section 5; *Treatise* pp. 232–233; the 1862 equations (from the 1890 reprint, not
  from the 1862 Phil. Mag. printing).
- Read from OCR text only: Cranefield, Duhem.
- The Royal Society's own scan and Maxwell's manuscript or proofs were not seen.
- The statement that the minus in (F) survived because it cancels against (G) and
  (H) in Part V is an inference from the algebra.

## 12. Page images in this directory

All images here are crops cut from public scans of 19th-century printings. The underlying
works (Maxwell died in 1879; the 1865 journal and the 1890 edition are long out of
copyright) are in the public domain, and each source marks its scan as public domain or
not in copyright (checked 2026-12-17 via the Wikimedia Commons API and the archive.org
metadata API). Cropping adds no new copyrightable content. The crops are distributed here
as public-domain material; they are **not** covered by the repository's Apache-2.0 licence.

| Prefix | Source | Copyright status recorded by the source |
|---|---|---|
| `commons_pNNN_*` | Wikimedia Commons, [`File:A Dynamical Theory of the Electromagnetic Field.pdf`](https://commons.wikimedia.org/wiki/File:A_Dynamical_Theory_of_the_Electromagnetic_Field.pdf), scan of Phil. Trans. R. Soc. Lond. 155 (1865). `NNN` is the printed page. | "Public domain" (Commons categories *PD Old*, *CC-PD-Mark*) |
| `smithsonian_pNNN_*` | Internet Archive, [`dynamicaltheoryo00maxw`](https://archive.org/details/dynamicaltheoryo00maxw), Smithsonian Libraries copy of the 1865 printing | "Not in copyright. The Library knows of no copyright restrictions on this item." |
| `scipapers1890_pNNN_MMM` | Internet Archive, [`scientificpapers01maxw`](https://archive.org/details/scientificpapers01maxw), *The Scientific Papers of James Clerk Maxwell*, vol. 1 (ed. W. D. Niven, 1890; Dover facsimile reprint), Boston University Mugar Memorial Library copy. Two facing pages, `NNN` and `MMM`. | `NOT_IN_COPYRIGHT` |

Files:

- Commons, 1865: `commons_p465_intro_list_top.png`, `commons_p465_intro_list_bottom.png`
  (§ 18 summary of (A)–(H)); `commons_p480_eqA.png`, `commons_p482_eqB.png`,
  `commons_p482_eqC.png`, `commons_p484_eqD.png`, `commons_p485_eqE.png`,
  `commons_p485_eqF.png`, `commons_p485_eqG.png`, `commons_p485_eqH.png` (the twenty
  equations); `commons_p490_s79_energy.png`, `commons_p491_s79_force_eq43.png`,
  `commons_p495_s86_eq51-52.png`, `commons_p504_s106_eq95-97.png`,
  `commons_p510_s115_ohm.png`, `commons_p510_s115_rho_p_series.png` (later uses, section 5).
- Smithsonian, 1865: `smithsonian_p485_eqE.png`, `smithsonian_p485_eqF.png`,
  `smithsonian_p485_eqG.png`, `smithsonian_p485_eqH.png`.
- 1890 reprint: `scipapers1890_p554_555.png`, `scipapers1890_p556_557.png`,
  `scipapers1890_p558_559.png`.

The other page images consulted for this check (full pages of the Commons and Smithsonian
scans, 1890 pp. 560–595 and the 1862 *Physical Lines of Force* pages, *Treatise* 1873 vol. 2
pp. 232–233) are not included; they can be viewed at the sources above and at
[`electricandmagne02maxwrich`](https://archive.org/details/electricandmagne02maxwrich)
(*Treatise*). The sign of (F) and (G) on p. 485 is visible in `commons_p485_eqF.png`,
`commons_p485_eqG.png` and in the independent Smithsonian copy.
