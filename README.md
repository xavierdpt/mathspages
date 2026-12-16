# mathspages

Maths notes in Markdown, published at <https://xavierdpt.github.io/mathspages/>.

## Adding a page

Create a `.md` file in `docs/` (use folders to group pages) and push to `main`.
The menu updates itself and the site is republished automatically.

Formulas use `$...$` inline and `$$...$$` for display. See
[docs/writing-maths.md](docs/writing-maths.md) for examples.

## Previewing locally

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
.venv/bin/zensical serve
```

Then open <http://127.0.0.1:8000/mathspages/>.
