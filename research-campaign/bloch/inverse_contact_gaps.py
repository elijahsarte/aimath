"""OpenAI Codex. Hermite exclusion from two double contacts and a third opposite ray."""
from inverse_contact import Q,C,S
from inverse_hermite import fourth_projection_cap

K=Q('130.732')


def floor(product):
    return S-K*product**2/48


def check():
    assert __debug__ and fourth_projection_cap()+C<K
    for level,product,width in [('.452','.00558','.0373'),('.45201','.0052','.036')]:
        assert (2*Q(width))**2<=Q(product)
        bound=floor(Q(product))
        assert bound>Q(level)
        print(level,product,width,float(bound))


if __name__=='__main__':
    check()
