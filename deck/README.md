# The slides

**[Programs in space](https://claude.ai/artifact/8VLbQqpUs8w9M3rwJ4Z7Ra)** explains the project to a
reader who knows programming languages and has basic undergraduate physics. It is the best first
overview for a person. This folder is its source. The published page is a **public** Claude artifact made of
the three files `index.html`, `deck.js` and `style.css`. To read it locally open `index.html` in a browser.

The [explainer](../explainer/index.html) is an earlier, shorter introduction. The slides have replaced it as
the place where new results are explained.

## What is where

`node deck/check.mjs --list` prints the number, id and title of every slide.

| Part | Contents |
|---|---|
| In short | seven slides that stand on their own: the approach, an example and the general results, for a reader from programming languages or systems |
| Programs, Memory models, Shape, Motion, Patterns, Closed spaces | the talk, one idea per slide. Most parts end with a question to check oneself |
| Summary | known against new, how far to trust it, where to go on |
| Further | denser slides for browsing, in six chapters. Each names the slides that it builds on |
| Reference | the theory on one page, all results, earlier work, table of the shortest tests, words |

In `index.html` each slide is a `<section>` with an id. In `deck.js` the function of the same name in `init` draws
its figure when the slide is first shown. Text shrinks to fit the window, from 24 px in the talk and 20 px in the further slides, down to 15 px. Colors are variables in
`style.css`, with one set for each theme in the Aa menu.

## The order of the talk

Someone who has reached a slide should have understood everything before it. So a slide of the talk uses only what earlier
slides explain, and introduces one new thing.

- Mark a word with `<dfn>` where it is explained, and do not use it earlier. Only "In short" may use such words, in their
  everyday sense or with a short explanation on the spot.
- A slide of the talk refers only to earlier slides. The summary may point to the further slides.
- A result that needs more than the talk explains goes to "Further", with `data-chapter`, and with `data-needs` listing the
  ids that it builds on.
- "In short" has to stay complete by itself, since many readers stop there. Keep it at seven slides.

`check.mjs` checks the words, the links and `data-needs`. Whether a step is small enough takes a reader who has not seen the
slides. After a larger change let someone read them in order and name the first thing that is not clear.

## Changing a slide

1. Take the claim from the [notes](../notes/README.md), with its hypotheses, not from another slide.
2. Edit the files. Refer to a slide by id, `<a class="to" href="#tides">slide</a>`. The number is filled in.
3. If the result matters for the whole, also update the slides `results`, `known`, `whole`, `summary` and `morespace` or its neighbors.
4. Run `node deck/check.mjs`. It takes about 25 seconds and needs Node 22 and Chromium (set `CHROME`, or install Playwright's
   headless shell). It opens every slide at five window sizes and in two themes, moves the sliders, and reports errors,
   overflow, clipped labels, wrapped footers and wrong links. It also
   checks each set of triples on the source slide, all choices for two sums,
   both parity thresholds, all nine pairs of gate labels before and after
   the exchange, both sources and all switch settings and reports,
   all eight graphs in the privacy example, the four pentagon measurements,
   all 64 sign lists and their reversals,
   each five-site graph,
   each group on the seven-lab slide,
   the missing arcs and sample points around the rate threshold.
5. Look at the result: `node deck/check.mjs --shot tides --skin night --size 1280x640 --out tides.png`.
   Several ids separated by commas, or `all`, go to a folder.
6. Commit, then publish.

## How the slides are written

- Plain and direct. They explain, they do not promote: no selling, no big numbers for effect, no ratings, no
  teasing questions. Describe the object first, then what it shows.
- Short sentences and everyday words. Say "a universe at rest", not "an ultrastatic product".
- A program is a list of `x ← 1` (write) and `x → 1` (read).
- The footer has one line each for **Known**, **Added here** and **How surprising?** The talk leaves out the last one. Known results get a name and a
  year. "Added here" claims only that searches found nothing earlier.
- A new result is never listed under "also". Results without a slide go to the Reference slides on more results.
- State what nobody has refereed. Correct a slide as soon as a note corrects a claim.

## Publishing

Only a Claude session signed in as the owner can publish. Use the `claude-artifacts` tools. Others can
edit and check the files here and leave publishing for later.

- Artifact id `3ca4def8-50d5-4821-a1bb-4729df5e2e39`, title "Programs in space", shared with everyone who has the link.
- Read the live version with `get_artifact` first. `list_files` gives the SHA-256 of each live file. They should equal those of the
  last published commit (`git show COMMIT:deck/index.html | sha256sum`). If not, someone published from elsewhere. Read the live
  files and keep those changes.
- Call `publish_files` with that version as `base_version`, `shared_live` set to `public`, `artifact_title` set to the title,
  a short label, and the three files under the names above. Do not publish this README or the check script.
- Everyone can read the page. Keep names, account details, machine paths and private links out of it.
