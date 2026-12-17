# Release notes: preparing MaxwellLean for a public GitHub repository

Status: prepared on branch, **not published**. No GitHub repository, remote or push has been
created.

## Proposed repository

- **Name:** `maxwell-1865-lean`
  (alternatives: `MaxwellLean`, the Lean package name; `maxwell1865-formal`)
- **Description (one line):** Lean 4 formalisation of all 20 equations of Maxwell's 1865
  "Dynamical Theory", with machine-checked proofs that the printed (F) and (G) signs are
  inconsistent, Poynting, waves, Heaviside form, and a Physlib bridge.
- **Topics:** `lean4`, `mathlib`, `physlib`, `formal-verification`, `theorem-proving`,
  `electromagnetism`, `maxwell-equations`, `history-of-physics`, `mathematical-physics`

## What is included

| Path | Why |
|---|---|
| `MaxwellLean.lean`, `MaxwellLean/*.lean` | The library (13 files, no `sorry`, no new axioms). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Build configuration. Physlib is now a **git** dependency pinned to `3a61c790632fbb863b1a9a0f42cb9ff83a46af4f`; Lean `v4.36.0`; Mathlib `v4.36.0` comes from Physlib's manifest. |
| `docs/scans-1865/VERDICT.md` + 23 PNG crops | Evidence for the central historical claim: the (F) and (G) signs are in the printed 1865 paper. All crops come from public-domain scans with recorded source URLs (see `NOTICE`). |
| `scripts/check-no-sorry.py` | CI check for `sorry`/`admit` outside comments. |
| `scripts/link-physlib-packages.sh` | Optional local speed-up (reuse a built Physlib checkout); not required. |
| `.github/workflows/build.yml` | CI: `leanprover/lean-action@v1.7.1` (`lake exe cache get` + `lake build`) and the no-sorry check. |
| `README.md` | Statements, assumptions, build instructions, status/novelty, prior work, citation. |
| `LICENSE` (Apache-2.0), `NOTICE` | Licence and third-party/public-domain attributions. |

## What was changed or removed, and why

- **Removed `archive/`** (`Scratch1865.lean`, `ScratchGauge.lean`, `README.md`): superseded
  scratch drafts, already ported into `MaxwellLean/`, never built.
- **Removed old workflows** `lean_action_ci.yml` (template with GitHub Pages write
  permissions and docgen), `create-release.yml` and `update.yml` (template Mathlib-update and
  release-tag automation, not suited to a project whose Mathlib is pinned through Physlib).
  Replaced by a single `build.yml` with read-only permissions.
- **Portability:** removed every absolute local path (`lakefile.toml`, `lake-manifest.json`,
  README build section, helper script default, and ~110 lines of local scratch-directory image
  paths at the end of `VERDICT.md`, now replaced by a source/licence table).
- **Renamed** `docs/scans-1865/_sp_pair_*.png` to `scipapers1890_p*.png` so the file name
  says where each crop comes from.
- **Updated wording** from "as transcribed / not yet checked against the scan" to "as
  printed" in README and Lean doc comments, since the scan check has been done (comments only;
  no statement changed).

## Licence findings

- Repository code and docs: Apache-2.0, `Copyright (c) 2026 The authors`.
- Dependencies (Physlib, Mathlib and Mathlib's dependencies): all Apache-2.0; none of their
  code is vendored here.
- Page crops in `docs/scans-1865/` (23 files): all three sources record public-domain status
  (checked 2026-12-17 through the Wikimedia Commons API and the archive.org metadata API):
  - Wikimedia Commons PDF of Phil. Trans. 155 (1865): "Public domain" (PD-old, CC PD Mark).
  - archive.org `dynamicaltheoryo00maxw` (Smithsonian Libraries): "Not in copyright".
  - archive.org `scientificpapers01maxw` (Boston University): `NOT_IN_COPYRIGHT`.
  No crop had an unclear source, so none was removed.
- No other third-party files are in the repository.

## Verification done

- `lake build` succeeds locally with the **git** dependency in `lakefile.toml` (resolved
  against a local Physlib checkout at the pinned commit via the optional link script; no
  Mathlib download). `lake env true` accepted the hand-edited manifest without rewriting it.
- `#print axioms` on `charge_frozen`, `poynting_joule`, `heaviside`, `wave_H`,
  `lorenzScalar_eq_zero`, `Maxwell1873.physlibMaxwell`, `Maxwell1873.isExtrema`: only
  `propext`, `Classical.choice`, `Quot.sound`.
- `scripts/check-no-sorry.py`: no occurrences.
- Privacy scan (tokens, keys, emails, `/home/`, local user and host names, internal URLs) of
  the working tree: clean.

## Open questions and risks for the owner

1. **Git history is not clean.** Earlier commits contain the author identity
   (name and a personal/company email address in the author field), absolute local paths and
   local scratch-directory paths. Pushing this branch as is publishes all of that. Recommended:
   publish a single squashed commit on a fresh orphan branch, authored with a neutral identity
   or a GitHub `noreply` address, e.g.
   `git checkout --orphan public && git commit -m "Initial public release"` (after setting
   `user.name`/`user.email`). Not done here because it rewrites history.
2. **First CI run is untested.** CI could not be run without a GitHub repository. Physlib has
   no prebuilt cache in this setup, so the first run compiles the needed Physlib modules
   (`timeout-minutes: 300`); later runs use the GitHub cache. Check that
   `lake exe cache get` works with Mathlib as a transitive dependency.
3. **Repository URL** is a placeholder (`<repository URL>`) in the README citation and clone
   command; fill in after creating the repo. Consider adding a `CITATION.cff`.
4. **Novelty claims.** The README says (G) was noted by Arthur (2013) and that no prior source
   was found for (F), but that Darrigol (2000), Buchwald (1985) and Siegel (1991) were not
   checked. Checking those before announcing would be prudent.
5. **"The authors".** Decide whether to name authors (README citation, LICENSE) or keep the
   anonymous form.
6. **Repository size.** The 23 PNG crops total about 22 MB. Acceptable for GitHub, but they
   could be downscaled or moved to a release asset if a smaller clone matters.
