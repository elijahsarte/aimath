"""OpenAI Codex. Check generated translation units from the single-build refactor."""
from price_diagonal import write_diagonal
from price_block import write_block
from price_vector import write_vector
from price_condition import write_condition
from price_domains import write_domains
from tempfile import TemporaryDirectory
from hashlib import sha256

# Main translation units only. Included headers have their own mathematical audits.
CHECKS=(
    (write_diagonal,(),'fc03ae4978b9864b496c89c94aab8c8c61b825189c15f5fb28f638d2b384a758'),
    (write_diagonal,(True,),'9f5bd1db26dfc2ebbe6bfdf247e85f61928b6a33e35b123bbc4524fe7ad25f61'),
    (write_block,(),'7053adcd3fdb28b8397ca3c9e7b4d02e87b7fe56763008f190457c6f7c77dbc0'),
    (write_vector,(),'3e602b37c8aafbe99013c983dc61b53f44985bc82fcb394d1e0ca457f68d420e'),
    (write_condition,(),'8db2f2f5be0900b2b3555b8459d9ef7d4964bacd37d1798f637fd246e533584d'),
    (write_domains,(),'dda4e9cac84c7f255449cf754de3c12fb30af7a955d641175fbb3aa4fc4ff208'),
)

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        for write,args,expected in CHECKS:
            assert sha256(write(tmp,*args).read_bytes()).hexdigest()==expected,write.__name__
    print('PASS',len(CHECKS))
