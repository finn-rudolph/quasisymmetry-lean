"""Generate fragments in an isolated directory for the publication driver."""
from pathlib import Path
import os

OUT = Path(os.environ["TRANSVERSE_OUT"])

def write(name, text):
    (OUT / f'Transverse{name}.lean').write_text(text)
