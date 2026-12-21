# Hope Is Here

Aaron Alderman directs this ongoing collaboration with Claude, ChatGPT (OpenAI), Grok, and a wider panel of AI agents and language models.

- [Explore how the applications fit together](https://aaron-alderman.github.io/hope-is-here/walkthrough.html)
- [Read the theory](https://aaron-alderman.github.io/hope-is-here/theory.html)
- [Inspect the application source and proofs](https://aaron-alderman.github.io/hope-is-here/source.html)
- [Read the Christian Stewardship Covenant and licenses](https://aaron-alderman.github.io/hope-is-here/stewardship.html)

Open `docs/index.html` to browse a local copy.

Use `tools/release-local.ps1 -Mode release -Encounter <encounter-portable.exe> -ProofRuntime <native-proof-executable> -Shared <shared-directory> -Lean <lean.exe> -Stage <fresh-directory>` for full local release admission without Node. Use the same XML-capable Encounter runtime and `shared` renderer directory as the site build. For `-ProofRuntime`, use the native portable build with the `/2` frontend. The runtime source builds that executable with `cargo build --release --no-default-features --features portable-cli --bin encounter-portable`. You can omit `-ProofRuntime` if `-Encounter` already supports both the file/XML ports and `/2`. The stage must be outside the candidate. The verifier writes `generated/verification.txt` inside that stage.

Use `tools/release-local.ps1 -Mode check-theory -Encounter <encounter-portable.exe> -Stage <fresh-directory>` to verify just the seal and the theory replay. Encounter reads the eleven XML sources in the declared order, checks their schema and references, and builds REL twice in separate runtime invocations. The verifier compares both outputs byte for byte with the sealed `theory/theory.rel`. The `check` and `release` modes also run this replay.

Use `-Mode check-proofs` with the two runtime paths and a fresh stage to run the native Encounter proof suite after the theory replay. The staged compatibility lowering reads the declared Formation modules, checks their grants and calls against the sealed levels, and preserves the authored proof assertions. The native linker admits every declared process, including helpers outside `proof.all`. The runner then requires all 40 named proof groups to pass. Per-group results are in `native-proof/proofs.rel`. `-Mode check-seal` verifies only the recorded seal, and `-Mode seal` writes a proposed seal under the stage’s `generated` directory.

Use `-Mode check-parity` with the two runtime paths, `-Lean <lean.exe>`, and a fresh stage to add the independent Lean audit and all nine parity matrices. Encounter and Lean each produce their own results. The verifier compares 4,151 ordered rows and checks the Frontier restart against uninterrupted execution. The stage keeps both outputs under `native-proof/parity/` and `lean-check/parity/`. The `check` and `release` modes run these comparisons as well.

Use `-Mode check-site` with the XML-capable runtime, the shared renderer directory, and a fresh stage to check the site on its own. The verifier reads routes from the page XML and Guide sources, checks anchors and local references in the sealed HTML, and compares the embedded source catalogue with a native rebuild. External URLs are outside this local check.

Release admission is a local verification result. The seal identifies the checked files, and independent attestation of its root happens outside the repository.
